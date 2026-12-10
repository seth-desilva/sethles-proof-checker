// Checks the project prepare.mjs wrote in work/ with `lake comparator`, which
// builds and exports the upload inside a bubblewrap sandbox and compares it
// with the challenge (Lean's "Validating Proofs" guide). Writes the result.
//
// Before that, outside the sandbox and before any uploaded code runs:
// - with Mathlib, the built Mathlib (MATHLIB_BASE, restored from the
//   workflow's cache) is moved into the project, and every Mathlib module
//   the proof imports is confirmed built. Mathlib is never compiled during a
//   check: if anything is missing, the job fails and the proof waits.
// - `lake resolve-deps` writes the manifest comparator needs.
// Both run only our lakefile and the pinned Mathlib, never uploaded code.
import { spawn, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync } from 'node:fs';
import { BUDGET_MINUTES, MATHLIB_BASE, summary, timed, writeResult } from './common.mjs';
import { judge } from './judge.mjs';
import { nativeTier } from './native.mjs';

const meta = JSON.parse(readFileSync('work/meta.json', 'utf8'));

function sh(cmd, args) {
	console.log(`$ ${cmd} ${args.join(' ')}`);
	const r = spawnSync(cmd, args, { cwd: 'work', stdio: 'inherit' });
	if (r.status !== 0) throw new Error(`${cmd} ${args.join(' ')} failed (${r.status})`);
}

let t = Date.now();
sh('lake', ['--version']); // fetches the toolchain (elan)
timed('Lean toolchain', t);

if (meta.mathlib) {
	if (!existsSync(`${MATHLIB_BASE}/.lake/packages/mathlib`))
		throw new Error(`no built Mathlib at ${MATHLIB_BASE}: the mathlib job should have restored it`);
	t = Date.now();
	mkdirSync('work/.lake', { recursive: true });
	// Moved, not copied: this VM checks this one proof, and only the mathlib
	// job ever saves the cache, so nothing here can reach a later check.
	sh('mv', [`${MATHLIB_BASE}/.lake/packages`, '.lake/packages']);
	timed('Mathlib moved into the project', t);
}

t = Date.now();
sh('lake', ['resolve-deps']);
timed('dependencies resolved', t);

if (meta.mathlib) {
	t = Date.now();
	// Fails (instead of building) if any of them would need compiling.
	sh('lake', ['build', '--no-build', ...meta.mathlibImports]);
	timed(`Mathlib confirmed built (${meta.mathlibImports.length} imported modules)`, t);
}

// The check itself, streamed to the log as it goes.
t = Date.now();
console.log(`$ lake comparator --json (budget ${BUDGET_MINUTES} minutes)`);
const run = await new Promise((done) => {
	const p = spawn(
		'timeout',
		['--kill-after=60', `${BUDGET_MINUTES}m`, 'lake', 'comparator', '--json'],
		{
			cwd: 'work',
			env: { ...process.env, LEAN_NUM_THREADS: '4' },
			stdio: ['ignore', 'pipe', 'inherit']
		}
	);
	let stdout = '';
	p.stdout.on('data', (d) => (stdout += d));
	p.on('close', (status) => done({ status, stdout }));
});
timed('lake comparator', t);

let { status, note } = judge(run.status, run.stdout, BUDGET_MINUTES);
console.log(run.stdout.slice(0, 20000));
// Stopped only on native_decide's axioms: the native_decide tier (native.mjs).
let nativeChecks = null;
if (status === 'native') {
	const config = JSON.parse(readFileSync('work/comparator.json', 'utf8'));
	({ status, note, nativeChecks } = nativeTier(config.theorem_names, config.solution_module));
}
writeResult({ number: meta.number, sha256: meta.sha256, status, nativeChecks, note });
const firstLine = (note ?? '').split('\n')[0].slice(0, 200);
summary(`proof #${meta.number}: ${status}${firstLine ? ` (${firstLine})` : ''}`);
