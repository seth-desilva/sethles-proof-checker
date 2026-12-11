// Lists the proofs waiting for a check, as the check job's matrix. Only
// their numbers: each check job reads the rest from the site itself.
//
// A regular run takes proofs with the default budget. A run started for one
// proof (ONLY_PROOF, the workflow's `proof` input) takes just that proof, if
// it still waits: one the site owner allowed a longer check.
import { get, output } from './common.mjs';

/** Proofs per regular run; the rest wait for the next. */
const PER_RUN = 8;

const only = process.env.ONLY_PROOF ?? '';
if (only && !/^\d{1,9}$/.test(only)) throw new Error('the proof input must be a proof number');

const { proofs } = await get('/knights/proofs/pending.json');
const list = (
	only
		? proofs.filter((p) => p.number === Number(only))
		: proofs.filter((p) => !p.budgetMinutes).slice(0, PER_RUN)
).map((p) => ({ number: p.number }));
console.log(
	only
		? list.length
			? `checking #${only} on its own`
			: `#${only} isn't waiting; nothing to do`
		: list.length
			? `waiting: ${proofs.map((p) => `#${p.number}${p.budgetMinutes ? ' (own run)' : ''}`).join(', ')}; checking ${list.length} now`
			: 'nothing waiting for a regular run'
);
output('proofs', JSON.stringify(list));
output('any', list.length ? 'true' : 'false');
