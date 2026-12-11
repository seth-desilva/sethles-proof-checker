// The native_decide tier. comparator stops a proof that uses native_decide at
// its axiom check (it can't permit those axioms: each would have to be in the
// challenge too), after it built the proof and found its theorems state the
// claim exactly. This finishes the check:
//
// 1. The upload's files may not do what could make a native_decide axiom lie:
//    name an axiom like native_decide's own (`_native`), add declarations from
//    a metaprogram, or swap in other code (implemented_by, extern).
// 2. The proof is exported again, in the sandbox, as comparator exports it.
// 3. NativeAudit.lean (ours; the toolchain's parser) lists every axiom the
//    theorems rest on: each must be one of Lean's standard three, or a
//    native_decide axiom stating exactly `decide p = true`.
// 4. The kernel replays the whole export (leanchecker, in the sandbox), those
//    axioms assumed: everything else is kernel-checked.
//
// Passing means: checked by the kernel, except N finite checks that ran as
// compiled code when the proof was built. That trusts Lean's compiler, and the
// build (in the sandbox) to have evaluated them, as native_decide does.
import { spawnSync } from 'node:child_process';
import { closeSync, existsSync, mkdirSync, openSync, readdirSync, readFileSync, statSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { summary, timed } from './common.mjs';

/** The export and the kernel replay, each. */
export const NATIVE_MINUTES = 60;

const AUDIT = new URL('./NativeAudit.lean', import.meta.url).pathname;

/** What in an upload's files rules out trusting its native_decide checks. */
const FORBIDDEN = [
	[/_native\b/, 'mentions `_native` (the names native_decide gives its axioms)'],
	[/@\[[^\]]*\b(implemented_by|extern)\b/, 'swaps in other code (implemented_by or extern)'],
	[/\battribute\s*\[[^\]]*\b(implemented_by|extern)\b/, 'swaps in other code (implemented_by or extern)'],
	[/\b(addDecl|addAndCompile|axiomDecl)\b/, 'adds declarations from a metaprogram']
];

/**
 * Lean source without its comments (`--` to the end of the line, `/- … -/`,
 * nested) and string literals, each replaced by a space: what remains is code.
 */
export function codeOnly(text) {
	let out = '';
	let depth = 0;
	for (let i = 0; i < text.length; i++) {
		const c = text[i];
		const two = text.slice(i, i + 2);
		if (depth) {
			if (two === '/-') (depth++, i++);
			else if (two === '-/') (depth--, i++, depth || (out += ' '));
			continue;
		}
		if (two === '/-') {
			depth = 1;
			i++;
		} else if (two === '--') {
			while (i < text.length && text[i] !== '\n') i++;
			out += '\n';
		} else if (c === '"') {
			for (i++; i < text.length && text[i] !== '"'; i++) if (text[i] === '\\') i++;
			out += ' ';
		} else if (c === "'" && !/[\w'.!?]/.test(text[i - 1] ?? ' ')) {
			// A character literal ('a', '"', '\n'); a ' after a name is part of it (h').
			const len = text[i + 1] === '\\' ? 4 : 3;
			if (text[i + len - 1] === "'") (out += ' ', (i += len - 1));
			else out += c;
		} else out += c;
	}
	return out;
}

/** Why a file rules out the native_decide tier, or null. Comments and strings don't count. */
export function forbiddenIn(text) {
	const code = codeOnly(text);
	return FORBIDDEN.find(([re]) => re.test(code))?.[1] ?? null;
}

function leanFiles(dir) {
	const out = [];
	for (const name of readdirSync(dir)) {
		const p = join(dir, name);
		if (statSync(p).isDirectory()) out.push(...leanFiles(p));
		else if (name.endsWith('.lean')) out.push(p);
	}
	return out;
}

function out(cmd, args) {
	const r = spawnSync(cmd, args, { cwd: 'work', encoding: 'utf8' });
	if (r.status !== 0) throw new Error(`${cmd} ${args.join(' ')} failed: ${r.stderr}`);
	return r.stdout.trim();
}

/**
 * Run a command in a bubblewrap sandbox like comparator's: the file system
 * read-only, home directories hidden except what is bound back read-only, no
 * network, a fresh /tmp. Standard output goes to `stdoutFile` if given.
 */
function sandboxed(cmd, args, { readable, env, stdoutFile, minutes }) {
	const fd = stdoutFile ? openSync(stdoutFile, 'w') : 'pipe';
	const bwrap = [
		'--ro-bind', '/', '/',
		'--tmpfs', '/home', '--tmpfs', '/root', '--tmpfs', '/run/user', '--tmpfs', '/tmp',
		'--dir', '/tmp/home', '--dev', '/dev', '--proc', '/proc', '--clearenv',
		...readable.flatMap((p) => ['--ro-bind', p, p]),
		'--tmpfs', '/run', '--tmpfs', '/var',
		...Object.entries({ ...env, HOME: '/tmp/home' }).flatMap(([k, v]) => ['--setenv', k, v]),
		'--unshare-all', '--die-with-parent', '--new-session', '--chdir', '/tmp',
		'--', cmd, ...args
	];
	const r = spawnSync('timeout', ['--kill-after=30', `${minutes}m`, 'bwrap', ...bwrap], {
		stdio: ['ignore', fd, 'pipe'],
		encoding: 'utf8',
		maxBuffer: 16 << 20
	});
	if (stdoutFile) closeSync(fd);
	return { status: r.status, stdout: stdoutFile ? '' : r.stdout, stderr: r.stderr ?? '' };
}

/**
 * The native_decide tier for the project in work/, after comparator stopped
 * only on native_decide axioms: { status, nativeChecks, note }.
 *
 * Each step gets NATIVE_MINUTES, or for a proof the site owner allowed a
 * longer check, whatever is left before `deadline` (ms) of its `budget`
 * (minutes, for all of the check).
 */
export function nativeTier(theorems, solutionModule, { deadline = null, budget = null } = {}) {
	const minutes = () =>
		deadline ? Math.max(1, Math.floor((deadline - Date.now()) / 60_000)) : NATIVE_MINUTES;
	const tooSlow = (what) =>
		deadline
			? `${what} ran past the ${budget}-minute budget`
			: `${what} took over ${NATIVE_MINUTES} minutes`;
	// 1. The files.
	for (const file of leanFiles('work/upload')) {
		const why = forbiddenIn(readFileSync(file, 'utf8'));
		if (why)
			return {
				status: 'native',
				nativeChecks: null,
				note: `it rests on native_decide, and ${file.slice('work/upload/'.length)} ${why}, so its native_decide checks can't be trusted to the compiler`
			};
	}

	const project = resolve('work');
	const prefix = out('lean', ['--print-prefix']);
	const leanPath = out('lake', ['env', 'printenv', 'LEAN_PATH']);
	const dir = resolve('native');
	mkdirSync(dir, { recursive: true });
	const exportFile = join(dir, 'export.ndjson');
	const env = { PATH: `${prefix}/bin:/usr/bin:/bin`, LEAN_ABORT_ON_PANIC: '1' };

	// 2. The export.
	let t = Date.now();
	const exp = sandboxed(join(prefix, 'bin', 'leanexport'), [solutionModule, '--', ...theorems], {
		readable: [project, prefix],
		env: { ...env, LEAN_PATH: leanPath },
		stdoutFile: exportFile,
		minutes: minutes()
	});
	timed('native_decide tier: export', t);
	if (exp.status === 124 || exp.status === 137)
		return { status: 'timeout', nativeChecks: null, note: tooSlow('exporting it') };
	if (exp.status !== 0 || !existsSync(exportFile))
		throw new Error(`the export failed (${exp.status}): ${exp.stderr.slice(-2000)}`);

	// 3. The axioms (our program, outside the sandbox: it only reads the export).
	t = Date.now();
	const audit = spawnSync(join(prefix, 'bin', 'lean'), ['--run', AUDIT, exportFile, ...theorems], {
		encoding: 'utf8',
		maxBuffer: 16 << 20
	});
	timed('native_decide tier: axioms listed', t);
	let found;
	try {
		found = JSON.parse(audit.stdout.trim().split('\n').pop());
	} catch {
		throw new Error(`the axiom audit failed (${audit.status}): ${audit.stderr.slice(-2000)}`);
	}
	if (found.bad.length)
		return {
			status: 'rejected',
			nativeChecks: null,
			note: `it uses ${found.bad.length === 1 ? 'an axiom' : 'axioms'} beyond Lean's standard three and native_decide's: ${found.bad
				.slice(0, 5)
				.map((b) => `${b.name} (${b.why})`)
				.join('; ')}`
		};

	// 4. The kernel, over everything.
	t = Date.now();
	const kernel = sandboxed(join(prefix, 'bin', 'leanchecker'), ['--from-export', exportFile], {
		readable: [exportFile, prefix],
		env,
		minutes: minutes()
	});
	timed('native_decide tier: kernel replay', t);
	if (kernel.status === 124 || kernel.status === 137)
		return { status: 'timeout', nativeChecks: null, note: tooSlow('the kernel replay') };
	if (kernel.status !== 0)
		return {
			status: 'rejected',
			nativeChecks: null,
			note: `the kernel rejects it: ${(kernel.stdout + kernel.stderr).trim().slice(0, 700)}`
		};
	summary(`native_decide tier: ${found.native} check(s); the kernel accepts everything else`);
	return {
		status: 'native',
		nativeChecks: found.native,
		note: `${found.native} native_decide check${found.native === 1 ? '' : 's'} ran as compiled code when it was built; the kernel checked everything else`
	};
}
