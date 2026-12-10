// Checks the project prepare.mjs wrote in work/ with `lake comparator`, which
// builds and exports the upload inside a bubblewrap sandbox and compares it
// with the challenge (Lean's "Validating Proofs" guide). Writes the result.
//
// Before that, outside the sandbox: `lake resolve-deps` writes the manifest
// comparator needs, and with Mathlib, `lake exe cache get` fetches its
// prebuilt files. Both run only our lakefile and the pinned Mathlib, never
// uploaded code (comparator resolves again, sandboxed, itself).
import { spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { BUDGET_MINUTES, writeResult } from './common.mjs';
import { judge } from './judge.mjs';

const meta = JSON.parse(readFileSync('work/meta.json', 'utf8'));
const result = (status, note = null) =>
	writeResult({ number: meta.number, sha256: meta.sha256, status, nativeChecks: null, note });

function lake(args, { allowFail = false } = {}) {
	console.log(`$ lake ${args.join(' ')}`);
	const r = spawnSync('lake', args, { cwd: 'work', stdio: 'inherit' });
	if (r.status !== 0 && !allowFail) throw new Error(`lake ${args.join(' ')} failed (${r.status})`);
	return r.status;
}

lake(['--version']); // fetches the toolchain (elan)
lake(['resolve-deps']);
if (meta.mathlib) lake(['exe', 'cache', 'get']);

console.log(`$ lake comparator --json (budget ${BUDGET_MINUTES} minutes)`);
const run = spawnSync(
	'timeout',
	['--kill-after=60', `${BUDGET_MINUTES}m`, 'lake', 'comparator', '--json'],
	{
		cwd: 'work',
		encoding: 'utf8',
		maxBuffer: 512 * 1024 * 1024,
		env: { ...process.env, LEAN_NUM_THREADS: '4' }
	}
);
process.stderr.write(run.stderr ?? '');

const { status, note } = judge(run.status, run.stdout ?? '', BUDGET_MINUTES);
console.log((run.stdout ?? '').slice(0, 20000));
result(status, note);
