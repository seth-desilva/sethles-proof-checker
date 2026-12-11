// Lists the proofs waiting for a check, as the check job's matrix. Only
// their numbers: each check job reads the rest from the site itself.
import { get, output } from './common.mjs';

/** Proofs per run; the rest wait for the next (every 15 minutes). */
const PER_RUN = 8;

const { proofs } = await get('/knights/proofs/pending.json');
const list = proofs.slice(0, PER_RUN).map((p) => ({ number: p.number }));
console.log(
	list.length
		? `waiting: ${proofs.map((p) => `#${p.number}`).join(', ')}; checking ${list.length} now`
		: 'nothing waiting'
);
output('proofs', JSON.stringify(list));
output('any', list.length ? 'true' : 'false');
