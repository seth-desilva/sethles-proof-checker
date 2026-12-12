// Lists the proofs waiting for a check, as the check job's matrix. Only
// their numbers: each check job reads the rest from the site itself.
//
// A run started for one proof (ONLY_PROOF, the workflow's `proof` input)
// takes just that proof, if it still waits. The site starts one such run per
// proof, a few at a time, smallest file first (its checker-dispatch.ts).
//
// A shared run (the fallback schedule, or started here by hand) takes proofs
// with the default budget, in the site's order, but only while the site
// isn't starting runs itself (pending.json's siteStarts): otherwise it would
// check the same proofs as the site's runs.
import { get, output } from './common.mjs';

/** Proofs per shared run; the rest wait for the next. */
const PER_RUN = 8;

const only = process.env.ONLY_PROOF ?? '';
if (only && !/^\d{1,9}$/.test(only)) throw new Error('the proof input must be a proof number');

const { proofs, siteStarts } = await get('/knights/proofs/pending.json');
const shared = !only && !siteStarts;
const list = (
	only
		? proofs.filter((p) => p.number === Number(only))
		: shared
			? proofs.filter((p) => !p.budgetMinutes).slice(0, PER_RUN)
			: []
).map((p) => ({ number: p.number }));
console.log(
	only
		? list.length
			? `checking #${only}`
			: `#${only} isn't waiting; nothing to do`
		: !shared
			? 'the site starts a run for each waiting proof; nothing to do here'
			: list.length
				? `waiting: ${proofs.map((p) => `#${p.number}${p.budgetMinutes ? ' (own run)' : ''}`).join(', ')}; checking ${list.length} now`
				: 'nothing waiting for a shared run'
);
output('proofs', JSON.stringify(list));
output('any', list.length ? 'true' : 'false');
