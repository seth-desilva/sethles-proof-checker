// Shared by the checker's steps. Plain Node (20+), no dependencies.
import { appendFileSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';

export const SITE = (process.env.SITE ?? 'https://sethl.es').replace(/\/$/, '');

/** The toolchain every proof is built with: the site library's. */
export const TOOLCHAIN = readFileSync(new URL('../lean-toolchain', import.meta.url), 'utf8').trim();

/** The one Mathlib release proofs may use: the one tagged for the toolchain, pinned by commit. */
export const MATHLIB = {
	git: 'https://github.com/leanprover-community/mathlib4',
	tag: 'v4.37.0-rc1',
	rev: '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
};

/** Lean's standard axioms: the only ones a proof may use (lean/CLAIMS.md §4). */
export const STANDARD_AXIOMS = ['propext', 'Quot.sound', 'Classical.choice'];

/** Minutes a proof's check may take before it counts as too slow. */
export const BUDGET_MINUTES = 45;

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
	const { proofs } = await get('/knights/proof/pending.json');
	return proofs.find((p) => p.number === number) ?? null;
}
