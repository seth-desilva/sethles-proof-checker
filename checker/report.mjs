// Signs each result with PROOF_CHECK_SECRET (HMAC-SHA256 of the exact body)
// and posts it to the site. Runs no uploaded code. Reports only proofs the
// site still lists as waiting, with the file hash it lists.
import { createHmac } from 'node:crypto';
import { existsSync, readdirSync, readFileSync } from 'node:fs';
import { get, SITE } from './common.mjs';

const STATUSES = new Set(['verified', 'native', 'rejected', 'timeout', 'error']);
const secret = process.env.PROOF_CHECK_SECRET;
if (!secret) throw new Error('PROOF_CHECK_SECRET is not set');

const files = existsSync('results')
	? readdirSync('results').filter((f) => /^result-\d+\.json$/.test(f))
	: [];
if (!files.length) {
	console.log('no results to report');
	process.exit(0);
}
const { proofs } = await get('/knights/proofs/pending.json');
const waiting = new Map(proofs.map((p) => [p.number, p]));
/** A budget as the site and the results give it: whole minutes, or null (the default). */
const minutes = (v) => (Number.isInteger(v) && v > 0 ? v : null);

let failed = false;
for (const f of files) {
	const r = JSON.parse(readFileSync(`results/${f}`, 'utf8'));
	if (
		!Number.isInteger(r.number) ||
		f !== `result-${r.number}.json` ||
		!STATUSES.has(r.status) ||
		typeof r.sha256 !== 'string' ||
		(r.note !== null && typeof r.note !== 'string') ||
		typeof r.checker !== 'string'
	) {
		console.log(`${f}: malformed, skipped`);
		failed = true;
		continue;
	}
	const now = waiting.get(r.number);
	if (now?.sha256 !== r.sha256) {
		console.log(`proof #${r.number}: no longer waiting with that file, skipped`);
		continue;
	}
	// The site owner may have allowed it a longer check (or taken that back)
	// while this one ran: the site would refuse this result, so don't send it.
	if (minutes(now.budgetMinutes) !== minutes(r.budgetMinutes)) {
		console.log(`proof #${r.number}: now waiting for a check with another budget, skipped`);
		continue;
	}
	const body = JSON.stringify({
		number: r.number,
		sha256: r.sha256,
		status: r.status,
		nativeChecks: Number.isInteger(r.nativeChecks) ? r.nativeChecks : null,
		note: r.note === null ? null : r.note.slice(0, 1000),
		log: process.env.RUN_URL ?? null,
		checker: r.checker.slice(0, 200),
		at: new Date().toISOString(),
		budgetMinutes: minutes(r.budgetMinutes)
	});
	const signature = 'sha256=' + createHmac('sha256', secret).update(body).digest('hex');
	const res = await fetch(`${SITE}/api/proofs/${r.number}/check`, {
		method: 'POST',
		headers: {
			'content-type': 'application/json',
			'user-agent': 'sethles-proof-checker',
			'x-signature-256': signature
		},
		body
	});
	console.log(`proof #${r.number}: ${r.status} -> ${res.status} ${await res.text()}`);
	if (res.status === 401 || res.status >= 500) failed = true;
}
if (failed) process.exit(1);
