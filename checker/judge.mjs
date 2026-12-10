// What a `lake comparator --json` run says about a proof: { status, note }.
// Throws when the run says nothing about the proof (the checker's own
// trouble: no sandbox, no report), so the job fails and the proof waits.

/**
 * Why a step failed, briefly: a missing theorem, Lean's own error lines
 * ("File.lean:4:0: …"), or failing those, the end of its output.
 */
function text(step) {
	const o = step?.output ?? {};
	const s = String(
		typeof o.str === 'string'
			? o.str
			: o.str
				? Object.values(o.str).join('\n')
				: o.proc
					? [o.proc.stderr, o.proc.stdout].filter(Boolean).join('\n')
					: JSON.stringify(o)
	).trim();
	const clip = (t) => (t.length > 700 ? t.slice(0, 700) + '…' : t);
	const missing = s.match(/Constant (\S+) not found in environment/);
	if (missing) return `${missing[1]} isn't a theorem of the main file`;
	const errors = s
		.split('\n')
		.filter((l) => /\.lean:\d+:\d+:/.test(l) && /error/i.test(l))
		.map((l) => l.replace(/^error:\s*/, '').trim());
	if (errors.length) return clip([...new Set(errors)].slice(0, 3).join('\n'));
	return s.length > 700 ? '…' + s.slice(-700) : s;
}

/**
 * @param {number | null} exitCode comparator's, through `timeout` (124/137: killed)
 * @param {string} stdout its JSON report
 * @param {number} budgetMinutes
 */
export function judge(exitCode, stdout, budgetMinutes) {
	if (exitCode === 124 || exitCode === 137)
		return { status: 'timeout', note: `over the ${budgetMinutes}-minute budget` };
	let report;
	try {
		report = JSON.parse(stdout);
	} catch {
		// Exit 2 (couldn't run: sandbox, manifest, config) prints no report.
		throw new Error(`lake comparator exited ${exitCode} without a report`);
	}
	if (report.sandboxed !== true) throw new Error('comparator ran without its sandbox');
	if (exitCode === 0 && report.judgement === 'accepted') return { status: 'verified', note: null };

	// Comparator's steps in order; the first failure says what went wrong.
	const r = report.report ?? {};
	const kernels = r.kernel_reports ?? {};
	const steps = [
		['resolve_dependencies', 'error', 'resolving dependencies'],
		['build_challenge', 'error', 'building the statement'],
		['export_challenge', 'error', 'exporting the statement'],
		['build_solution', 'rejected', "the proof doesn't build"],
		['export_solution', 'rejected', "the proof's theorems couldn't be read"],
		['compare_statements', 'rejected', "its theorems don't state the claim exactly"],
		['check_axioms', 'rejected', "it uses an axiom beyond Lean's standard three"]
	];
	for (const [key, status, what] of steps) {
		if (r[key]?.judgement !== 'failure') continue;
		const detail = text(r[key]);
		// native_decide's axioms can't be permitted by name, so a proof using
		// it stops here, after its statements were compared and matched.
		if (
			key === 'check_axioms' &&
			/Illegal axiom detected: '[^']*\._native\.(native_)?decide\.ax/.test(detail)
		)
			return { status: 'native', note: `it rests on native_decide: ${detail}` };
		return { status, note: `${what}: ${detail}` };
	}
	for (const [name, step] of Object.entries(kernels))
		if (step?.judgement === 'failure')
			return { status: 'rejected', note: `the kernel (${name}) rejects it: ${text(step)}` };
	throw new Error(`lake comparator exited ${exitCode} with no failing step`);
}
