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
// - for a proof that may use native_decide, its source is read (gate.mjs):
//   the native_decide tier passes only a proof whose source can't mislead it.
import { spawn, spawnSync } from 'node:child_process';
import { closeSync, existsSync, mkdirSync, openSync, readFileSync, statfsSync } from 'node:fs';
import { readClipped } from './clip.mjs';
import {
	BUDGET_MINUTES,
	MATHLIB_BASE,
	MAX_BUDGET_MINUTES,
	summary,
	timed,
	writeResult
} from './common.mjs';
import { sourceGate } from './gate.mjs';
import { judge } from './judge.mjs';
import { nativeTier } from './native.mjs';

const meta = JSON.parse(readFileSync('work/meta.json', 'utf8'));

function sh(cmd, args) {
	console.log(`$ ${cmd} ${args.join(' ')}`);
	const r = spawnSync(cmd, args, { cwd: 'work', stdio: 'inherit' });
	if (r.status !== 0) throw new Error(`${cmd} ${args.join(' ')} failed (${r.status})`);
}

const gb = (n) => `${(n / 2 ** 30).toFixed(1)} GB`;

/**
 * Memory, swap and disk now, and the processes using the most memory: in the
 * log every few minutes while comparator runs (it prints nothing until it
 * ends), so a runner that dies (out of memory or disk) leaves a trace.
 */
function resources() {
	try {
		return usage();
	} catch (e) {
		return `(couldn't read memory and disk: ${e.message})`; // never stops the check
	}
}

/** /proc/meminfo, in bytes. */
function meminfo() {
	const mem = {};
	for (const m of readFileSync('/proc/meminfo', 'utf8').matchAll(/^(\w+):\s+(\d+) kB/gm))
		mem[m[1]] = Number(m[2]) * 1024;
	return mem;
}

/**
 * The backstop: when available memory and free swap together fall below
 * this, comparator is stopped and the proof gets an 'error' result saying
 * so. A runner that runs out dies (GitHub: "lost communication"), often hours
 * in, and reports nothing; proof #95's build log once took 11 GB of memory
 * and 13 GB of swap.
 */
const MIN_LEFT = 2 * 2 ** 30;

/** How full memory is, in words, when it is nearly full (else null). */
function nearlyOut() {
	try {
		const mem = meminfo();
		if (!mem.MemTotal || mem.MemAvailable + mem.SwapFree >= MIN_LEFT) return null;
		return (
			`${gb(mem.MemTotal - mem.MemAvailable)} of ${gb(mem.MemTotal)} of memory and ` +
			`${gb(mem.SwapTotal - mem.SwapFree)} of ${gb(mem.SwapTotal)} of swap in use`
		);
	} catch {
		return null; // never stops the check by itself
	}
}

function usage() {
	const mem = meminfo();
	const disk = statfsSync('/');
	const top = (spawnSync('ps', ['-eo', 'rss=,comm=', '--sort=-rss'], { encoding: 'utf8' }).stdout ?? '')
		.trim()
		.split('\n')
		.slice(0, 3)
		.map((l) => l.trim().split(/\s+/))
		.map(([rss, name]) => `${name} ${gb(Number(rss) * 1024)}`)
		.join(', ');
	return (
		`memory ${gb(mem.MemTotal - mem.MemAvailable)} of ${gb(mem.MemTotal)} in use, ` +
		`swap ${gb(mem.SwapTotal - mem.SwapFree)} of ${gb(mem.SwapTotal)}, ` +
		`disk ${gb(disk.bavail * disk.bsize)} free; most memory: ${top}`
	);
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

// Read the source now, while everything the reading rests on is still ours.
// Its answer counts only if comparator stops at native_decide's axioms.
let gate = { ok: false, why: 'its source never mentions native_decide' };
if (meta.sources.some((s) => /native/.test(readFileSync(`work/${s.path}`, 'utf8')))) {
	sh('lake', ['build', 'Knights']); // the site library, whose syntax and names it reads with
	gate = await sourceGate(meta.sources);
	summary(`source for the native_decide tier: ${gate.ok ? 'fine' : gate.why}`);
}

// A longer check the site owner allowed: one budget for comparator and the
// native_decide tier together, instead of 3 hours plus up to two (at most
// MAX_BUDGET_MINUTES, to fit the job's limit). Otherwise the default.
const allowed = meta.budgetMinutes ? Math.min(meta.budgetMinutes, MAX_BUDGET_MINUTES) : null;
const budget = allowed ?? BUDGET_MINUTES;
const deadline = allowed ? Date.now() + allowed * 60_000 : null;

// The check itself. Its JSON report goes to a file: it holds the whole output
// of every step (the upload's build log, for one), which for a big proof is
// more than one JavaScript string can hold. readClipped shortens it.
t = Date.now();
console.log(
	`$ lake comparator --json (budget ${budget} minutes${allowed ? ', for all of the check' : ''})`
);
console.log(`at the start: ${resources()}`);
const REPORT = 'comparator-report.json';
const reportFile = openSync(REPORT, 'w');
const minutes = () => Math.round((Date.now() - t) / 60_000);
const watch = setInterval(() => console.log(`after ${minutes()} min: ${resources()}`), 5 * 60_000);
// Its own process group (detached), so the backstop can stop `timeout` and
// lake together. Comparator's sandboxes (bubblewrap) die with lake.
const comparator = spawn('timeout', ['--kill-after=60', `${budget}m`, 'lake', 'comparator', '--json'], {
	cwd: 'work',
	env: { ...process.env, LEAN_NUM_THREADS: '4' },
	stdio: ['ignore', reportFile, 'inherit'],
	detached: true
});
function stopComparator() {
	try {
		process.kill(-comparator.pid, 'SIGKILL');
	} catch {
		comparator.kill('SIGKILL');
	}
}
// A cancelled job (the site owner stopped the check) stops it too.
for (const signal of ['SIGINT', 'SIGTERM'])
	process.on(signal, () => {
		stopComparator();
		process.exit(1);
	});
let outOfMemory = null;
const backstop = setInterval(() => {
	const full = nearlyOut();
	if (!full || outOfMemory) return;
	outOfMemory = `${full} after ${minutes()} minutes`;
	console.log(`stopping comparator, nearly out of memory: ${resources()}`);
	stopComparator();
}, 5_000);
const status0 = await new Promise((done) => comparator.on('close', (status) => done(status)));
clearInterval(watch);
clearInterval(backstop);
closeSync(reportFile);
timed('lake comparator', t);
console.log(`at the end: ${resources()}`);

/** What came of comparator: the judge's verdict, unless it was stopped. */
function verdict() {
	if (outOfMemory)
		return {
			status: 'error',
			note: `it needed more memory than the server has, so its check was stopped (${outOfMemory})`
		};
	// 137 before the budget ran out: killed, but not by `timeout` (the
	// kernel's out-of-memory killer, most likely).
	if (status0 === 137 && Date.now() - t < budget * 60_000)
		return {
			status: 'error',
			note: `its check was killed after ${minutes()} minutes, most likely for lack of memory`
		};
	const report = readClipped(REPORT);
	if (report.clipped)
		summary(
			`comparator's report: ${gb(report.bytes)}, ${report.clipped} of its outputs shortened to their start and end`
		);
	// All of it, unless it is long: the start, and the end (where each
	// step's error output is).
	const text = report.text;
	console.log(text.length <= 200_000 ? text : `${text.slice(0, 100_000)}\n…\n${text.slice(-100_000)}`);
	return judge(status0, text, budget);
}
let { status, note } = verdict();
// Stopped only on native_decide's axioms: the native_decide tier (native.mjs),
// with what is left of an allowed budget.
let nativeChecks = null;
if (status === 'native') {
	const config = JSON.parse(readFileSync('work/comparator.json', 'utf8'));
	if (deadline && deadline - Date.now() < 60_000)
		({ status, note } = {
			status: 'timeout',
			note: `over the ${allowed}-minute budget: comparator used it all, leaving none for its native_decide checks`
		});
	else
		({ status, note, nativeChecks } = nativeTier(config.theorem_names, config.solution_module, {
			gate,
			deadline,
			budget: allowed
		}));
}
writeResult({
	number: meta.number,
	sha256: meta.sha256,
	status,
	nativeChecks,
	note,
	budgetMinutes: meta.budgetMinutes ?? null
});
const firstLine = (note ?? '').split('\n')[0].slice(0, 200);
summary(`proof #${meta.number}: ${status}${firstLine ? ` (${firstLine})` : ''}`);
