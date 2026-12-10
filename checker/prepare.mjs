// Unpacks one waiting proof into work/: a project of ours (our lakefile and
// toolchain, the site library, the challenge) holding the upload's Lean
// modules. Runs no uploaded code: it only reads text. Sets the step output
// `ready` when there is something for Lean to check; a proof that can't be
// set up gets an 'error' result here instead.
import { createHash } from 'node:crypto';
import { mkdirSync, rmSync, writeFileSync } from 'node:fs';
import { dirname } from 'node:path';
import { inflateRawSync } from 'node:zlib';
import { get, MATHLIB, output, STANDARD_AXIOMS, thisProof, TOOLCHAIN, writeResult } from './common.mjs';

const LIMITS = {
	fileBytes: 64 * 1024 * 1024, // the upload itself
	entries: 5000,
	leanBytes: 4 * 1024 * 1024, // one .lean file
	totalLeanBytes: 32 * 1024 * 1024,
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
 * The upload's modules, as module name -> source, reachable from its main
 * file, with the main module's name and whether it needs Mathlib.
 */
function solutionModules(proof, bytes) {
	if (proof.kind === 'lean') {
		const text = new TextDecoder('utf-8', { fatal: true }).decode(bytes);
		return fromFiles(new Map([['Solution.lean', text]]), 'Solution.lean', ['']);
	}
	const entries = zipEntries(bytes);
	const skip = /(^|\/)(\.lake|lake-packages|\.git|__MACOSX)\//;
	for (const e of entries) {
		if (e.name.startsWith('/') || e.name.includes('\\') || e.name.split('/').includes('..'))
			refuse(`the zip has an unsafe path: ${JSON.stringify(e.name)}`);
	}
	const lean = entries.filter(
		(e) => e.name.endsWith('.lean') && !skip.test(e.name) && !/(^|\/)lakefile\.lean$/.test(e.name)
	);
	if (!lean.length) refuse('the zip has no .lean files');
	let total = 0;
	const texts = new Map();
	const decoder = new TextDecoder('utf-8', { fatal: true });
	const read = (e) => {
		total += e.size;
		if (total > LIMITS.totalLeanBytes) refuse('the .lean files come to more than 32 MB');
		try {
			return decoder.decode(zipRead(bytes, e, LIMITS.leanBytes));
		} catch (err) {
			if (err instanceof Refusal) throw err;
			refuse(`${e.name} isn't UTF-8 text`);
		}
	};
	for (const e of lean) texts.set(e.name, read(e));

	// The main file: as named on upload (a path, a file name or a module name).
	let main = (proof.mainFile ?? '').trim().replace(/^\.\//, '');
	if (main && !main.endsWith('.lean') && /^[\w.']+$/.test(main)) main = toPath(main);
	let found;
	if (main) {
		found = [...texts.keys()].filter((n) => n === main || n.endsWith('/' + main));
		if (!found.length) refuse(`the main file, ${main}, isn't in the zip`);
		if (found.length > 1)
			refuse(`${main} matches several files (${found.join(', ')}); name it with its folder`);
	} else {
		found = [...texts.keys()].filter((n) => /^theorem\s+rule_1\b/m.test(texts.get(n)));
		if (found.length !== 1)
			refuse('no main file was named, and not exactly one file states rule_1');
	}
	const mainPath = found[0];

	// Where module names start: the upload's lakefile's srcDir if it says
	// (read as text, never run), else the main file's folder or one above it.
	const roots = [];
	for (const e of entries) {
		const m = e.name.match(/^(.*?)lakefile\.(toml|lean)$/);
		if (!m || skip.test(e.name) || !mainPath.startsWith(m[1])) continue;
		const text = zipRead(bytes, e, 64 * 1024).toString('utf8');
		const src =
			m[2] === 'toml'
				? text.split(/^\s*\[/m)[0].match(/^\s*srcDir\s*=\s*"([^"]*)"/m)?.[1]
				: text.match(/srcDir\s*:=\s*"([^"]*)"/)?.[1];
		if (src && !src.split('/').includes('..'))
			roots.push(m[1] + src.replace(/^\.\/?/, '').replace(/\/?$/, '/').replace(/^\/$/, ''));
		roots.push(m[1]);
	}
	const parts = mainPath.split('/').slice(0, -1);
	for (let i = parts.length; i >= 0; i--) roots.push(parts.slice(0, i).map((p) => p + '/').join(''));
	return fromFiles(texts, mainPath, [...new Set(roots)]);
}

/** The first module root under which the main file's imports all resolve. */
function fromFiles(texts, mainPath, roots) {
	let lastMissing = null;
	for (const root of roots) {
		if (!mainPath.startsWith(root)) continue;
		const modules = new Map();
		let mathlib = false;
		const queue = [mainPath];
		let ok = true;
		while (queue.length && ok) {
			const path = queue.shift();
			const module = toModule(path.slice(root.length));
			if (modules.has(module)) continue;
			if (!validModule(module))
				refuse(`${path} doesn't name a Lean module the checker accepts (letters, digits, _ and ')`);
			modules.set(module, texts.get(path));
			if (modules.size > LIMITS.modules) refuse(`more than ${LIMITS.modules} modules`);
			for (const imp of importsOf(texts.get(path))) {
				const top = imp.split('.')[0];
				if (top === 'Knights' || TOOLCHAIN_ROOTS.has(top)) continue;
				if (MATHLIB_ROOTS.has(top)) {
					mathlib = true;
					continue;
				}
				const local = root + toPath(imp);
				if (!texts.has(local)) {
					lastMissing = imp;
					ok = false;
					break;
				}
				queue.push(local);
			}
		}
		if (!ok) continue;
		for (const m of modules.keys())
			if (RESERVED.has(m.split('.')[0]))
				refuse(`its module ${m} takes a name the checker needs (${m.split('.')[0]})`);
		return { modules, main: toModule(mainPath.slice(root.length)), mathlib };
	}
	refuse(
		`it imports ${lastMissing}, which is neither in the zip nor Lean, the site library or Mathlib`
	);
}

// --- the project ------------------------------------------------------------

function lakefile(mathlib, solutionRoots) {
	return [
		'name = "proof_check"',
		'',
		...(mathlib
			? [
					'[[require]]',
					'name = "mathlib"',
					`git = "${MATHLIB.git}"`,
					`rev = "${MATHLIB.rev}" # ${MATHLIB.tag}`,
					''
				]
			: []),
		'[[lean_lib]]',
		'name = "Knights"',
		'',
		'[[lean_lib]]',
		'name = "Challenge"',
		'',
		'[[lean_lib]]',
		'name = "Solution"',
		`roots = [${solutionRoots.map((r) => JSON.stringify(r)).join(', ')}]`,
		''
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
	const { modules, main, mathlib } = solutionModules(proof, bytes);

	rmSync('work', { recursive: true, force: true });
	write('work/lean-toolchain', TOOLCHAIN + '\n');
	write('work/lakefile.toml', lakefile(mathlib, [...modules.keys()]));
	write('work/Challenge.lean', challenge);
	for (const [path, text] of Object.entries(library.files)) {
		if (!/^Knights(\/[A-Za-z0-9_]+)*\.lean$/.test(path))
			throw new Error(`unexpected library file ${path}`);
		write(`work/${path}`, text);
	}
	for (const [module, text] of modules) write(`work/${toPath(module)}`, text);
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
		JSON.stringify({ number: proof.number, sha256, main, mathlib, modules: [...modules.keys()] }) +
			'\n'
	);
	console.log(
		`proof #${proof.number}: ${modules.size} module(s), main ${main}, theorems ${theorems.join(', ')}${mathlib ? ', with Mathlib' : ''}`
	);
	output('ready', 'true');
} catch (err) {
	if (!(err instanceof Refusal)) throw err;
	writeResult({ number: proof.number, sha256, status: 'error', nativeChecks: null, note: err.message });
	output('ready', 'false');
}
