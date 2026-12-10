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
	fileBytes: 64 * 1024 * 1024, // the upload itself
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
		return resolveModules(new Map([['Solution.lean', bytes]]), 'Solution.lean', []);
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

	// Source folders the upload's lakefiles name (read as text, never run).
	const hints = [];
	for (const e of usable.filter((x) => isLakefile(x.name) && x.name.startsWith(root))) {
		const dir = e.name.slice(root.length, e.name.lastIndexOf('/') + 1);
		const text = zipRead(bytes, e, 64 * 1024).toString('utf8');
		for (const m of text.matchAll(/srcDir\s*(?:=|:=)\s*"([^"]*)"/g)) {
			const src = m[1].replace(/^\.\/?/, '').replace(/\/+$/, '');
			if (!src.split('/').includes('..')) hints.push(dir + (src ? src + '/' : ''));
		}
	}
	return resolveModules(files, mainPath.slice(root.length), hints);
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
		modules.set(path, { root, module });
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

/** Our lakefile: the site library, the challenge, and one library per source folder of the upload's. */
function lakefile(mathlib, modules) {
	const roots = [...new Set(modules.map((m) => m.root))].sort();
	return [
		'name = "proof_check"',
		'',
		...(mathlib ? [...MATHLIB_REQUIRE, ''] : []),
		'[[lean_lib]]',
		'name = "Knights"',
		'',
		'[[lean_lib]]',
		'name = "Challenge"',
		'',
		...roots.flatMap((root, i) => [
			'[[lean_lib]]',
			`name = "Solution${i}"`,
			`srcDir = ${JSON.stringify(('upload/' + root).replace(/\/$/, ''))}`,
			`roots = [${modules
				.filter((m) => m.root === root)
				.map((m) => JSON.stringify(m.module))
				.join(', ')}]`,
			''
		])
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
const library = await get('/knights/library/source.json');
if (library.toolchain !== TOOLCHAIN)
	throw new Error(`the site library needs ${library.toolchain}; this checker has ${TOOLCHAIN}`);

const bytes = Buffer.from(await get(proof.file, 'bytes'));
const sha256 = createHash('sha256').update(bytes).digest('hex');
if (sha256 !== proof.sha256)
	throw new Error(`proof #${proof.number}: the file's SHA-256 isn't the one the site recorded`);

try {
	if (bytes.length > LIMITS.fileBytes) refuse('the upload is over 64 MB');
	if (proof.library !== library.library)
		refuse(
			`written against ${proof.library}, but the site library is now ${library.library}; the statement may differ`
		);
	const challenge = await get(proof.challenge, 'text');
	const theorems = [...challenge.matchAll(/^theorem\s+(rule_\d+)\b/gm)].map((m) => m[1]);
	if (!theorems.length) throw new Error(`proof #${proof.number}: the challenge has no theorems`);
	const { files, modules, main, mathlib, mathlibImports } = unpack(proof, bytes);

	rmSync('work', { recursive: true, force: true });
	write('work/lean-toolchain', TOOLCHAIN + '\n');
	write('work/lakefile.toml', lakefile(mathlib, modules));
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
			modules: modules.map((m) => m.module)
		}) + '\n'
	);
	console.log(
		`proof #${proof.number}: ${modules.length} module(s) in ${new Set(modules.map((m) => m.root)).size} source folder(s), ${files.size} file(s), main ${main}, theorems ${theorems.join(', ')}${mathlib ? ', with Mathlib' : ''}`
	);
	output('ready', 'true');
	output('mathlib', mathlib ? 'true' : 'false');
} catch (err) {
	if (!(err instanceof Refusal)) throw err;
	writeResult({ number: proof.number, sha256, status: 'error', nativeChecks: null, note: err.message });
	output('ready', 'false');
}
