// The native_decide tier. comparator stops a proof that uses native_decide at
// its axiom check (it can't permit those axioms: each would have to be in the
// challenge too), after it built the proof and found its theorems state the
// claim exactly. This finishes the check:
//
// 1. The upload's source was read before it was built (gate.mjs): it uses
//    nothing that could make a native_decide axiom lie, by declaring one
//    itself, running a metaprogram, or giving a function other compiled code
//    than its definition.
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
import { existsSync, mkdirSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { summary, timed } from './common.mjs';
import { leanPrefix, out, sandboxed } from './sandbox.mjs';

/** The export and the kernel replay, each. */
export const NATIVE_MINUTES = 60;

const AUDIT = new URL('./NativeAudit.lean', import.meta.url).pathname;

/**
 * The native_decide tier for the project in work/, after comparator stopped
 * only on native_decide axioms: { status, nativeChecks, note }.
 *
 * `gate` is what reading its source said: { ok: true } or { ok: false, why }.
 *
 * Each step gets NATIVE_MINUTES, or for a proof the site owner allowed a
 * longer check, whatever is left before `deadline` (ms) of its `budget`
 * (minutes, for all of the check).
 */
export function nativeTier(theorems, solutionModule, { gate, deadline = null, budget = null }) {
	const minutes = () =>
		deadline ? Math.max(1, Math.floor((deadline - Date.now()) / 60_000)) : NATIVE_MINUTES;
	const tooSlow = (what) =>
		deadline
			? `${what} ran past the ${budget}-minute budget`
			: `${what} took over ${NATIVE_MINUTES} minutes`;
	// 1. The source.
	if (!gate.ok)
		return {
			status: 'native',
			nativeChecks: null,
			note: `it rests on native_decide, but ${gate.why}, so its native_decide checks can't be trusted to the compiler`
		};

	const project = resolve('work');
	const prefix = leanPrefix();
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
