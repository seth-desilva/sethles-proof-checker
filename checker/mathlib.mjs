// Builds MATHLIB_BASE: a project requiring nothing but the pinned Mathlib,
// with every package's built files (from Mathlib's own cache, never compiled
// here), then confirms the whole of Mathlib is up to date. Runs no uploaded
// code; the workflow caches the result, keyed by mathlib.json.
import { spawnSync } from 'node:child_process';
import { mkdirSync, rmSync, writeFileSync } from 'node:fs';
import { MATHLIB, MATHLIB_BASE, MATHLIB_REQUIRE, timed, TOOLCHAIN } from './common.mjs';

function lake(args) {
	console.log(`$ lake ${args.join(' ')}`);
	const r = spawnSync('lake', args, { cwd: MATHLIB_BASE, stdio: 'inherit' });
	if (r.status !== 0) throw new Error(`lake ${args.join(' ')} failed (${r.status})`);
}

rmSync(MATHLIB_BASE, { recursive: true, force: true });
mkdirSync(MATHLIB_BASE, { recursive: true });
writeFileSync(`${MATHLIB_BASE}/lean-toolchain`, TOOLCHAIN + '\n');
writeFileSync(
	`${MATHLIB_BASE}/lakefile.toml`,
	['name = "mathlib_base"', '', ...MATHLIB_REQUIRE, ''].join('\n')
);

let t = Date.now();
lake(['--version']);
lake(['resolve-deps']); // clones Mathlib and its dependencies; Mathlib's hook fetches its cache
timed(`Mathlib ${MATHLIB.tag}: clone and fetch its built files`, t);
t = Date.now();
lake(['exe', 'cache', 'get']); // in case the hook didn't
lake(['build', '--no-build', 'Mathlib']); // fails if any module would need compiling
timed('Mathlib: every module confirmed built', t);
