// Shared by the checker's steps. Plain Node (20+), no dependencies.
import { appendFileSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';

export const SITE = (process.env.SITE ?? 'https://sethl.es').replace(/\/$/, '');

/** The toolchain every proof is built with: the site library's. */
export const TOOLCHAIN = readFileSync(new URL('../lean-toolchain', import.meta.url), 'utf8').trim();

/**
 * The one Mathlib release proofs may use: the one tagged for the toolchain,
 * pinned by commit (mathlib.json, which also keys the workflow's cache).
 */
export const MATHLIB = JSON.parse(readFileSync(new URL('./mathlib.json', import.meta.url), 'utf8'));

/**
 * A project holding nothing but a built Mathlib (mathlib.mjs makes it, the
 * workflow caches it). Outside every proof's project, so no sandboxed build
 * can reach it; each check copies its packages.
 */
export const MATHLIB_BASE = process.env.MATHLIB_BASE ?? `${process.env.HOME}/mathlib-base`;

/** The lakefile lines that require that Mathlib (the same in the base and every proof). */
export const MATHLIB_REQUIRE = [
	'[[require]]',
	'name = "mathlib"',
	`git = "${MATHLIB.git}"`,
	`rev = "${MATHLIB.rev}" # ${MATHLIB.tag}`
];

/** A line on the run's summary page (and in the log). */
export function summary(line) {
	console.log(line);
	if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, `- ${line}
`);
}

/** Note how long a step took, in the log and on the run's summary page. */
export function timed(label, startMs) {
	summary(`${label}: ${((Date.now() - startMs) / 1000).toFixed(0)} s`);
}

/** Lean's standard axioms: the only ones a proof may use (lean/CLAIMS.md §4). */
export const STANDARD_AXIOMS = ['propext', 'Quot.sound', 'Classical.choice'];

/**
 * Minutes comparator may take on a proof before it counts as too slow. The
 * native_decide tier adds up to two hours more (native.mjs); with setup, it
 * all fits in the job's limit in check.yml (GitHub's own is 6 hours).
 */
export const BUDGET_MINUTES = 180;

/**
 * The most the site owner can allow one proof, for all of its check
 * (comparator and the native_decide tier together): 5½ hours, which with
 * setup fits the job's 355 minutes in check-one.yml (GitHub stops jobs at 6
 * hours). The site offers 4, 5 and 5½ hours.
 */
export const MAX_BUDGET_MINUTES = 330;

/** What did the checking, for the site's records. */
export const CHECKER = `proof-checker ${(process.env.GITHUB_SHA ?? 'local').slice(0, 7)}, ${TOOLCHAIN.split(':')[1]}`;

/** Read from the site: 'json', 'text' or 'bytes'. */
export async function get(path, as = 'json') {
	const r = await fetch(SITE + path, { headers: { 'user-agent': 'sethles-proof-checker' } });
	if (!r.ok) throw new Error(`${path}: HTTP ${r.status}`);
	if (as === 'json') return r.json();
	if (as === 'text') return r.text();
	return new Uint8Array(await r.arrayBuffer());
}

/** A step output for the workflow (single-line values only). */
export function output(name, value) {
	const line = `${name}=${String(value).replace(/[\r\n]/g, ' ')}\n`;
	if (process.env.GITHUB_OUTPUT) appendFileSync(process.env.GITHUB_OUTPUT, line);
	else process.stdout.write(`output ${line}`);
}

/** One proof's result, for the report job. */
export function writeResult(result) {
	mkdirSync('results', { recursive: true });
	const r = { ...result, checker: CHECKER };
	writeFileSync(`results/result-${r.number}.json`, JSON.stringify(r, null, 2) + '\n');
	console.log(`proof #${r.number}: ${r.status}${r.note ? ` (${r.note.split('\n')[0]})` : ''}`);
}

/** The proof this matrix job checks, from the site's list (null if no longer waiting). */
export async function thisProof() {
	const { number } = JSON.parse(process.env.PROOF ?? '{}');
	if (!Number.isInteger(number)) throw new Error('PROOF must name a proof number');
	const { proofs } = await get('/knights/proofs/pending.json');
	return proofs.find((p) => p.number === number) ?? null;
}
