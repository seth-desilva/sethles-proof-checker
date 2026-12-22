// Unpacks one waiting proof into work/: a project of ours (our lakefile and
// toolchain, the site library, the challenge) holding the upload's Lean
// modules. Runs no uploaded code: it only reads text. Sets the step output
// `ready` when there is something for Lean to check; a proof that can't be
// set up gets an 'error' result here instead.
import { createHash } from 'node:crypto';
import { mkdirSync, rmSync, writeFileSync } from 'node:fs';
import { dirname } from 'node:path';
import { inflateRawSync } from 'node:zlib';
import { get, MATHLIB_REQUIRE, output, STANDARD_AXIOMS, thisProof, TOOLCHAIN, writeResult } from './common.mjs';

const LIMITS = {
	uploadBytes: 64 * 1024 * 1024, // the upload itself
	entries: 5000,
	fileBytes: 64 * 1024 * 1024, // one file, unpacked
	totalBytes: 256 * 1024 * 1024, // all of them
	modules: 500
};

/** Top-level modules a proof may import from outside itself. */
const TOOLCHAIN_ROOTS = new Set(['Init', 'Std', 'Lean', 'Lake']);
const MATHLIB_ROOTS = new Set([
	'Mathlib',
	'Batteries',
	'Aesop',
	'Qq',
	'ProofWidgets',
	'Plausible',
	'ImportGraph',
	'LeanSearchClient'
]);
/** Names the upload's own modules can't take: ours, and every import root. */
const RESERVED = new Set(['Knights', 'Challenge', ...TOOLCHAIN_ROOTS, ...MATHLIB_ROOTS]);

class Refusal extends Error {}
const refuse = (message) => {
	throw new Refusal(message);
};

// --- zip ------------------------------------------------------------------

/** The central directory's entries. Stored and deflated entries only. */
function zipEntries(buf) {
	let eocd = -1;
	for (let i = buf.length - 22; i >= Math.max(0, buf.length - 22 - 0xffff); i--)
		if (buf.readUInt32LE(i) === 0x06054b50) {
			eocd = i;
			break;
		}
	if (eocd < 0) refuse("the upload isn't a zip archive");
	const count = buf.readUInt16LE(eocd + 10);
	const offset = buf.readUInt32LE(eocd + 16);
	if (count === 0xffff || offset === 0xffffffff) refuse('ZIP64 archives are not supported');
	if (count > LIMITS.entries) refuse(`more than ${LIMITS.entries} files in the zip`);
	const entries = [];
	let p = offset;
	for (let k = 0; k < count; k++) {
		if (p + 46 > buf.length || buf.readUInt32LE(p) !== 0x02014b50) refuse('a damaged zip archive');
		const nameLength = buf.readUInt16LE(p + 28);
		entries.push({
			flags: buf.readUInt16LE(p + 8),
			method: buf.readUInt16LE(p + 10),
			compressed: buf.readUInt32LE(p + 20),
			size: buf.readUInt32LE(p + 24),
			local: buf.readUInt32LE(p + 42),
			name: buf.toString('utf8', p + 46, p + 46 + nameLength)
		});
		p += 46 + nameLength + buf.readUInt16LE(p + 30) + buf.readUInt16LE(p + 32);
	}
	return entries;
}

/** One entry's bytes, refusing anything over `max` whatever its header says. */
function zipRead(buf, e, max) {
	if (e.flags & 1) refuse(`${e.name} is encrypted`);
	if (e.size > max) refuse(`${e.name} is over ${max / 1024 / 1024} MB`);
	if (buf.readUInt32LE(e.local) !== 0x04034b50) refuse('a damaged zip archive');
	const start = e.local + 30 + buf.readUInt16LE(e.local + 26) + buf.readUInt16LE(e.local + 28);
	const data = buf.subarray(start, start + e.compressed);
	let out;
	if (e.method === 0) out = data;
	else if (e.method === 8) {
		try {
			out = inflateRawSync(data, { maxOutputLength: max });
		} catch {
			refuse(`${e.name} couldn't be unpacked (or is over ${max / 1024 / 1024} MB)`);
		}
	} else refuse(`${e.name} uses an unsupported compression method`);
	if (out.length !== e.size) refuse(`${e.name} isn't the size its zip entry says`);
	return out;
}

// --- Lean source ----------------------------------------------------------

const IDENT = /^[A-Za-z_][A-Za-z0-9_']*$/;
const toModule = (path) => path.replace(/\.lean$/, '').split('/').join('.');
const toPath = (module) => module.split('.').join('/') + '.lean';
const validModule = (m) => m.split('.').every((c) => IDENT.test(c));

/** The modules a file imports (its header's import lines). */
function importsOf(text) {
	const out = [];
	for (const raw of text.replace(/\/-[\s\S]*?-\//g, ' ').split('\n')) {
		const line = raw.replace(/--.*$/, '').trim();
		if (!line || line === 'module' || line === 'prelude') continue;
		const m = line.match(/^(?:(?:public|private|meta)\s+)*import\s+(.*)$/);
		if (!m) break;
		for (const name of m[1].split(/\s+/)) if (name && name !== 'all') out.push(name);
	}
	return out;
}

/**
 * The upload as a project, laid out as uploaded (data files included: Lean
 * code may read them while it builds), with the modules reachable from its
 * main file. Each module is found under whichever source folder holds it, so
 * a project with several (one per library, or a srcDir) works as it is.
 *
 * Returns { files: Map(path -> bytes), modules: [{ path, root, module }],
 * main, mathlibImports }; paths are relative to the project's root.
 */
function unpack(proof, bytes) {
	if (proof.kind === 'lean') {
		decodeText('the file', bytes);
		const project = resolveModules(new Map([['Solution.lean', bytes]]), 'Solution.lean', []);
		return { ...project, native: new Set() };
	}
	const entries = zipEntries(bytes);
	for (const e of entries)
		if (e.name.startsWith('/') || e.name.includes('\\') || e.name.split('/').includes('..'))
			refuse(`the zip has an unsafe path: ${JSON.stringify(e.name)}`);
	const skip = /(^|\/)(\.lake|lake-packages|\.git|\.github|__MACOSX)\//;
	const isLakefile = (n) => /(^|\/)lakefile\.(toml|lean)$/.test(n);
	const usable = entries.filter((e) => !e.name.endsWith('/') && !skip.test(e.name));
	const lean = usable.filter((e) => e.name.endsWith('.lean') && !isLakefile(e.name));
	if (!lean.length) refuse('the zip has no .lean files');

	// The main file, as named on upload (a path, a file name or a module
	// name): an exact path first, else the one file ending that way.
	let main = (proof.mainFile ?? '').trim().replace(/^\.\//, '');
	if (main && !main.endsWith('.lean') && /^[\w.']+$/.test(main)) main = toPath(main);
	let mainPath;
	if (main) {
		const exact = lean.filter((e) => e.name === main);
		const ends = lean.filter((e) => e.name.endsWith('/' + main));
		const found = exact.length ? exact : ends;
		if (!found.length) refuse(`the main file, ${main}, isn't in the zip`);
		if (found.length > 1)
			refuse(`${main} matches several files (${found.map((e) => e.name).join(', ')}); name it with its folder`);
		mainPath = found[0].name;
	} else {
		const found = lean.filter((e) =>
			/^theorem\s+rule_1\b/m.test(decodeText(e.name, zipRead(bytes, e, LIMITS.fileBytes)))
		);
		if (found.length !== 1) refuse('no main file was named, and not exactly one file states rule_1');
		mainPath = found[0].name;
	}

	// The project's root: the deepest lakefile's folder above the main file,
	// else a single top folder everything sits in, else the zip's top.
	const lakeDirs = usable
		.filter((e) => isLakefile(e.name))
		.map((e) => e.name.slice(0, e.name.lastIndexOf('/') + 1))
		.filter((d) => mainPath.startsWith(d))
		.sort((x, y) => y.length - x.length);
	const tops = new Set(usable.map((e) => (e.name.includes('/') ? e.name.split('/')[0] + '/' : '')));
	const root = lakeDirs[0] ?? (tops.size === 1 && !tops.has('') ? [...tops][0] : '');

	// Its files, minus its own build setup (ours replaces it).
	const files = new Map();
	let total = 0;
	for (const e of usable) {
		if (!e.name.startsWith(root)) continue;
		const rel = e.name.slice(root.length);
		if (isLakefile(rel) || /(^|\/)(lake-manifest\.json|lean-toolchain)$/.test(rel)) continue;
		total += e.size;
		if (total > LIMITS.totalBytes) refuse(`the project comes to more than ${LIMITS.totalBytes >> 20} MB`);
		files.set(rel, zipRead(bytes, e, LIMITS.fileBytes));
	}

	// Source folders the upload's lakefiles name, and their libraries (read as
	// text, never run). The project's own lakefile first, then deeper ones.
	const hints = [];
	const libs = [];
	const lakefiles = usable
		.filter((x) => isLakefile(x.name) && x.name.startsWith(root))
		.sort((x, y) => x.name.split('/').length - y.name.split('/').length || x.name.localeCompare(y.name));
	for (const e of lakefiles) {
		const dir = e.name.slice(root.length, e.name.lastIndexOf('/') + 1);
		const text = zipRead(bytes, e, 64 * 1024).toString('utf8');
		for (const m of text.matchAll(/srcDir\s*(?:=|:=)\s*"([^"]*)"/g)) {
			const src = m[1].replace(/^\.\/?/, '').replace(/\/+$/, '');
			if (!src.split('/').includes('..')) hints.push(dir + (src ? src + '/' : ''));
		}
		libs.push(...(e.name.endsWith('.toml') ? tomlLibs(text) : leanLibs(text)));
	}
	const project = resolveModules(files, mainPath.slice(root.length), hints);
	return { ...project, native: precompiled(project.modules, libs) };
}

/**
 * The libraries a lakefile.toml declares: name, roots, globs, and whether
 * it asks for precompileModules. A small reader for the forms lakefiles use
 * (strings, booleans, arrays of strings); anything else is ignored.
 */
function tomlLibs(text) {
	const libs = [];
	let lib = null;
	const lines = text.split('\n');
	for (let i = 0; i < lines.length; i++) {
		const line = lines[i].trim();
		if (/^\[\[\s*lean_lib\s*\]\]/.test(line)) {
			libs.push((lib = { name: null, roots: null, globs: null, precompile: false }));
			continue;
		}
		if (line.startsWith('[')) {
			lib = null;
			continue;
		}
		const m = /^([A-Za-z_]+)\s*=\s*(.*)$/.exec(line);
		if (!lib || !m) continue;
		let value = m[2];
		// An array may run over several lines.
		while (value.startsWith('[') && !/\]\s*(#.*)?$/.test(value) && i + 1 < lines.length)
			value += ' ' + lines[++i].trim();
		const strings = [...value.matchAll(/"((?:[^"\\]|\\.)*)"/g)].map((x) => x[1]);
		if (m[1] === 'name') lib.name = strings[0] ?? null;
		else if (m[1] === 'roots') lib.roots = strings;
		else if (m[1] === 'globs') lib.globs = strings;
		else if (m[1] === 'precompileModules') lib.precompile = /^true\b/.test(value);
	}
	return libs.filter((l) => l.name);
}

/** The same, from a lakefile.lean, by its usual shapes (`lean_lib X where …`). */
function leanLibs(text) {
	const libs = [];
	const name = (n) => n.replace(/[«»]/g, '');
	const decls = [
		...text.matchAll(
			/^\s*(?:@\[[^\]]*\]\s*)?(lean_lib|lean_exe|require|package|target|extern_lib|input_file|input_dir)\b/gm
		)
	];
	for (const [i, d] of decls.entries()) {
		if (d[1] !== 'lean_lib') continue;
		const body = text.slice(d.index, decls[i + 1]?.index ?? text.length);
		const head = /lean_lib\s+(«[^»]+»|[\w.']+)/.exec(body);
		if (!head) continue;
		const roots = /\broots\s*:=\s*#\[([^\]]*)\]/.exec(body);
		const globs = /\bglobs\s*:=\s*#\[([^\]]*)\]/.exec(body);
		libs.push({
			name: name(head[1]),
			roots: roots ? [...roots[1].matchAll(/`(«[^»]+»|[\w.']+)/g)].map((x) => name(x[1])) : null,
			globs: globs
				? [...globs[1].matchAll(/\.(one|submodules|andSubmodules)\s+`(«[^»]+»|[\w.']+)/g)].map(
						([, kind, n]) => name(n) + (kind === 'one' ? '' : kind === 'submodules' ? '.+' : '.*')
					)
				: null,
			precompile: /\bprecompileModules\s*:=\s*true\b/.test(body)
		});
	}
	return libs;
}

/**
 * The upload's modules to compile to native code, as its lakefile asks
 * (precompileModules): checks that `native_decide` runs are then native
 * code rather than interpreted, often hours faster. A module belongs to the
 * first library that claims it, as in Lake: one of its roots or a module under
 * one, or one its globs match (`X`, `X.+` below X, `X.*` X and below).
 * What those modules import from the upload is compiled too, since native
 * code links against it. Only speed changes: the same code, in the sandbox.
 */
function precompiled(modules, libs) {
	const claims = (lib, m) =>
		(lib.roots ?? [lib.name]).some((r) => m === r || m.startsWith(r + '.')) ||
		(lib.globs ?? []).some((g) =>
			g.endsWith('.+')
				? m.startsWith(g.slice(0, -1))
				: g.endsWith('.*')
					? m === g.slice(0, -2) || m.startsWith(g.slice(0, -1))
					: m === g
		);
	const native = new Set(
		modules.filter((m) => libs.find((lib) => claims(lib, m.module))?.precompile).map((m) => m.module)
	);
	const byName = new Map(modules.map((m) => [m.module, m]));
	const queue = [...native];
	while (queue.length)
		for (const imp of byName.get(queue.shift())?.imports ?? [])
			if (!native.has(imp)) {
				native.add(imp);
				queue.push(imp);
			}
	return native;
}

function decodeText(name, bytes) {
	try {
		return new TextDecoder('utf-8', { fatal: true }).decode(bytes);
	} catch {
		refuse(`${name} isn't UTF-8 text`);
	}
}

/** The modules reachable from the main file, each with its source folder. */
function resolveModules(files, mainPath, hints) {
	const leanPaths = [...files.keys()].filter((p) => p.endsWith('.lean'));
	// The main file's folder: a named source folder above it, else its own.
	const mainRoot =
		hints.filter((h) => mainPath.startsWith(h)).sort((x, y) => y.length - x.length)[0] ??
		mainPath.slice(0, mainPath.lastIndexOf('/') + 1);
	const modules = new Map(); // path -> { root, module }
	const byName = new Map(); // module -> path
	const mathlibImports = new Set();
	const queue = [[mainPath, mainRoot]];
	while (queue.length) {
		const [path, root] = queue.shift();
		const module = toModule(path.slice(root.length));
		if (modules.has(path)) {
			if (modules.get(path).module !== module) refuse(`${path} is imported under two names`);
			continue;
		}
		if (!validModule(module))
			refuse(`${path} doesn't name a Lean module the checker accepts (letters, digits, _ and ')`);
		if (RESERVED.has(module.split('.')[0]))
			refuse(`its module ${module} takes a name the checker needs (${module.split('.')[0]})`);
		if (byName.has(module)) refuse(`two files are both module ${module}`);
		const local = [];
		modules.set(path, { root, module, imports: local });
		byName.set(module, path);
		if (modules.size > LIMITS.modules) refuse(`more than ${LIMITS.modules} modules`);
		for (const imp of importsOf(decodeText(path, files.get(path)))) {
			const top = imp.split('.')[0];
			if (top === 'Knights' || TOOLCHAIN_ROOTS.has(top)) continue;
			if (MATHLIB_ROOTS.has(top)) {
				mathlibImports.add(imp);
				continue;
			}
			const want = toPath(imp);
			const found = leanPaths.filter((p) => p === want || p.endsWith('/' + want));
			// Several candidates: the importer's own folder, then a named one.
			const pick =
				found.length === 1
					? found[0]
					: (found.find((p) => p === root + want) ??
						(found.filter((p) => hints.some((h) => p === h + want)).length === 1
							? found.find((p) => hints.some((h) => p === h + want))
							: null));
			if (!found.length)
				refuse(`it imports ${imp}, which is neither in the zip nor Lean, the site library or Mathlib`);
			if (!pick) refuse(`it imports ${imp}, which several files could be (${found.join(', ')})`);
			local.push(imp);
			queue.push([pick, pick.slice(0, pick.length - want.length)]);
		}
	}
	return {
		files,
		modules: [...modules].map(([path, m]) => ({ path, ...m })),
		main: modules.get(mainPath).module,
		mathlib: mathlibImports.size > 0,
		mathlibImports: [...mathlibImports].sort()
	};
}

// --- the project ------------------------------------------------------------

/**
 * Our lakefile: the site library, the challenge, and the upload's modules,
 * one library per source folder, split by whether they are precompiled.
 *
 * The site library's lean_lib isn't named Knights. Lake treats a library
 * named for its one root as a plugin, and Lean loads plugins after the
 * shared libraries of precompiled imports. A precompiled module whose native
 * code holds a site function as a value (a Decidable instance passed on, as
 * native_decide proofs do) then fails to load, its symbol not yet defined.
 * Under another name the site library is loaded first, as a dependency.
 *
 * allowNonModules: Mathlib is made for the module system, so Lake warns about
 * every file that imports it without a `module` header, and each module
 * repeats the warnings of everything it imports, once per import path. Over a
 * deep import graph that came to 7.7 GB of build output (proof #95), which
 * comparator holds in memory. Plain files importing Mathlib are fine; this
 * setting only turns the warning off.
 */
function lakefile(mathlib, modules, native) {
	const groups = new Map();
	for (const m of modules) {
		const key = JSON.stringify([m.root, native.has(m.module)]);
		if (!groups.has(key)) groups.set(key, []);
		groups.get(key).push(m.module);
	}
	return [
		'name = "proof_check"',
		'allowNonModules = true',
		'',
		...(mathlib ? [...MATHLIB_REQUIRE, ''] : []),
		'[[lean_lib]]',
		'name = "SiteLibrary"',
		'roots = ["Knights"]',
		'',
		'[[lean_lib]]',
		'name = "Challenge"',
		'',
		...[...groups.keys()].sort().flatMap((key, i) => {
			const [root, precompile] = JSON.parse(key);
			return [
				'[[lean_lib]]',
				`name = "Solution${i}"`,
				`srcDir = ${JSON.stringify(('upload/' + root).replace(/\/$/, ''))}`,
				`roots = [${groups
					.get(key)
					.map((m) => JSON.stringify(m))
					.join(', ')}]`,
				...(precompile ? ['precompileModules = true'] : []),
				''
			];
		})
	].join('\n');
}

function write(path, text) {
	mkdirSync(dirname(path), { recursive: true });
	writeFileSync(path, text);
}

const proof = await thisProof();
if (!proof) {
	console.log('no longer waiting; nothing to do');
	output('ready', 'false');
	process.exit(0);
}
// A longer check the site owner allowed (minutes, for all of it), or null:
// the default. Sent back with the result, which the site records only if
// the proof still has this budget.
const budgetMinutes =
	Number.isInteger(proof.budgetMinutes) && proof.budgetMinutes > 0 ? proof.budgetMinutes : null;
if (budgetMinutes) console.log(`proof #${proof.number}: allowed ${budgetMinutes} minutes in all`);
const library = await get('/knights/library/source.json');
if (library.toolchain !== TOOLCHAIN)
	throw new Error(`the site library needs ${library.toolchain}; this checker has ${TOOLCHAIN}`);

const bytes = Buffer.from(await get(proof.file, 'bytes'));
const sha256 = createHash('sha256').update(bytes).digest('hex');
if (sha256 !== proof.sha256)
	throw new Error(`proof #${proof.number}: the file's SHA-256 isn't the one the site recorded`);

try {
	if (bytes.length > LIMITS.uploadBytes) refuse('the upload is over 64 MB');
	if (proof.library !== library.library)
		refuse(
			`written against ${proof.library}, but the site library is now ${library.library}; the statement may differ`
		);
	const challenge = await get(proof.challenge, 'text');
	const theorems = [...challenge.matchAll(/^theorem\s+(rule_\d+)\b/gm)].map((m) => m[1]);
	if (!theorems.length) throw new Error(`proof #${proof.number}: the challenge has no theorems`);
	const { files, modules, main, mathlib, mathlibImports, native } = unpack(proof, bytes);

	rmSync('work', { recursive: true, force: true });
	write('work/lean-toolchain', TOOLCHAIN + '\n');
	write('work/lakefile.toml', lakefile(mathlib, modules, native));
	write('work/Challenge.lean', challenge);
	for (const [path, text] of Object.entries(library.files)) {
		if (!/^Knights(\/[A-Za-z0-9_]+)*\.lean$/.test(path))
			throw new Error(`unexpected library file ${path}`);
		write(`work/${path}`, text);
	}
	// The upload, as laid out (its own build setup left out), under upload/.
	for (const [path, data] of files) write(`work/upload/${path}`, data);
	write(
		'work/comparator.json',
		JSON.stringify(
			{
				challenge_module: 'Challenge',
				solution_module: main,
				theorem_names: theorems,
				permitted_axioms: STANDARD_AXIOMS
			},
			null,
			2
		) + '\n'
	);
	write(
		'work/meta.json',
		JSON.stringify({
			number: proof.number,
			sha256,
			main,
			mathlib,
			mathlibImports,
			modules: modules.map((m) => m.module),
			// For the native_decide tier's reading of the source (gate.mjs).
			sources: modules.map((m) => ({ module: m.module, path: `upload/${m.path}` })),
			precompiled: [...native].sort(),
			budgetMinutes
		}) + '\n'
	);
	console.log(
		`proof #${proof.number}: ${modules.length} module(s) in ${new Set(modules.map((m) => m.root)).size} source folder(s), ${files.size} file(s), main ${main}, theorems ${theorems.join(', ')}${mathlib ? ', with Mathlib' : ''}${native.size ? `, ${native.size} precompiled as its lakefile asks` : ''}`
	);
	output('ready', 'true');
	output('mathlib', mathlib ? 'true' : 'false');
} catch (err) {
	if (!(err instanceof Refusal)) throw err;
	writeResult({
		number: proof.number,
		sha256,
		status: 'error',
		nativeChecks: null,
		note: err.message,
		budgetMinutes
	});
	output('ready', 'false');
}
