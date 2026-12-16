// What a `lake comparator --json` run says about a proof: { status, note }.
// Throws when the run says nothing about the proof (the checker's own
// trouble: no sandbox, no report), so the job fails and the proof waits.

const clip = (t, n = 700) => (t.length > n ? t.slice(0, n) + '…' : t);
const tail = (t, n = 700) => (t.length > n ? '…' + t.slice(-n) : t);

/**
 * Why a step failed, briefly, and what kind of failure it was. From a step
 * that ran a process (Lake building, an export), by what Lake printed:
 * - 'lean': Lean's own error lines ("File.lean:4:0: …"; a bad import too)
 * - 'crashed': Lean stopped without one (a panic, deep recursion): Lake's
 *   "Lean exited with code N", and the first line Lean printed before it
 * - 'killed': Lean was killed (code 137), most likely for lack of memory
 * - 'lake': other errors from Lake
 * - 'silent': none of these; the output just stops, as when Lake itself is
 *   killed (proof #95: out of memory, with nothing said)
 * From a step that only reports ('missing', or else 'message'): its words.
 */
export function explain(step) {
	const o = step?.output ?? {};
	const out = o.proc ? String(o.proc.stdout ?? '') : '';
	const err = o.proc ? String(o.proc.stderr ?? '') : '';
	const s = String(
		typeof o.str === 'string'
			? o.str
			: o.str
				? Object.values(o.str).join('\n')
				: o.proc
					? [err, out].filter(Boolean).join('\n')
					: JSON.stringify(o)
	).trim();
	const missing = s.match(/Constant (\S+) not found in environment/);
	if (missing) return { kind: 'missing', detail: `${missing[1]} isn't a theorem of the main file` };
	const lines = s.split('\n');
	const errors = lines
		.filter((l) => /\.lean:\d+:\d+:/.test(l) && /error/i.test(l))
		.map((l) => l.replace(/^error:\s*/, '').trim());
	if (errors.length) return { kind: 'lean', detail: clip([...new Set(errors)].slice(0, 3).join('\n')) };
	if (!o.proc) return { kind: 'message', detail: tail(s) };

	const exit = lines.findIndex((l) => /Lean exited with code \d+/.test(l));
	if (exit >= 0) {
		const code = Number(lines[exit].match(/Lean exited with code (\d+)/)[1]);
		const before = lines.slice(0, exit);
		// "✖ [5/6] Building Certificate (1.2s)" → "Certificate"
		const module = before
			.findLast((l) => /^✖ \[\d+\/\d+\] /.test(l))
			?.replace(/^✖ \[\d+\/\d+\] \S+ /, '')
			.replace(/ \([^)]*\)$/, '');
		const where = module ? ` while building ${module}` : '';
		if (code === 137 || code === 9)
			return { kind: 'killed', detail: `Lean was killed${where} (exit code ${code})` };
		// Lake shows what Lean printed under "info: stderr:".
		const said = before.lastIndexOf('info: stderr:');
		const message = said >= 0 ? before.slice(said + 1).find((l) => l.trim()) : null;
		return {
			kind: 'crashed',
			detail: clip(`Lean stopped${where} (exit code ${code})${message ? `: ${message.trim()}` : ''}`)
		};
	}
	const lake = lines
		.map((l) => l.trim())
		.filter((l) => /^(error:|uncaught exception:)/.test(l) && l !== 'error: build failed')
		.map((l) => l.replace(/^error:\s*/, ''));
	if (lake.length) return { kind: 'lake', detail: clip([...new Set(lake)].slice(0, 3).join('\n')) };
	const failed = lines.findIndex((l) => l.startsWith('Some required targets logged failures'));
	if (failed >= 0)
		return { kind: 'lake', detail: clip(lines.slice(failed, failed + 4).join('\n').trim()) };
	const ends = [
		out.trim() && `its output ends: ${tail(out.trim(), 300)}`,
		err.trim() && `its error output ends: ${tail(err.trim(), 300)}`
	].filter(Boolean);
	return { kind: 'silent', detail: ends.join('; ') || 'it printed nothing' };
}

/**
 * For a step that was killed, or stopped without a word: the server couldn't
 * finish it, which says nothing about the proof.
 */
function unfinished(doing, { kind, detail }) {
	return {
		status: 'error',
		note:
			kind === 'killed'
				? `the server couldn't finish ${doing}: ${detail}, most likely for lack of memory`
				: `the server couldn't finish ${doing}: it stopped without an error from Lean or Lake, most likely killed for lack of memory (${detail})`
	};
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
		['resolve_dependencies', 'error', 'resolving dependencies', 'resolving its dependencies'],
		['build_challenge', 'error', 'building the statement', 'building the statement'],
		['export_challenge', 'error', 'exporting the statement', 'exporting the statement'],
		['build_solution', 'rejected', "the proof doesn't build", 'building it'],
		['export_solution', 'rejected', "the proof's theorems couldn't be read", 'reading its theorems'],
		['compare_statements', 'rejected', "its theorems don't state the claim exactly", 'comparing its theorems'],
		['check_axioms', 'rejected', "it uses an axiom beyond Lean's standard three", 'checking its axioms']
	];
	for (const [key, status, what, doing] of steps) {
		if (r[key]?.judgement !== 'failure') continue;
		const why = explain(r[key]);
		// native_decide's axioms can't be permitted by name, so a proof using
		// it stops here, after its statements were compared and matched.
		if (
			key === 'check_axioms' &&
			/Illegal axiom detected: '[^']*\._native\.(native_)?decide\.ax/.test(why.detail)
		)
			return { status: 'native', note: `it rests on native_decide: ${why.detail}` };
		if (why.kind === 'killed' || why.kind === 'silent') return unfinished(doing, why);
		return { status, note: `${what}: ${why.detail}` };
	}
	for (const [name, step] of Object.entries(kernels))
		if (step?.judgement === 'failure') {
			const why = explain(step);
			if (why.kind === 'killed' || why.kind === 'silent')
				return unfinished(`the kernel check (${name})`, why);
			return { status: 'rejected', note: `the kernel (${name}) rejects it: ${why.detail}` };
		}
	throw new Error(`lake comparator exited ${exitCode} with no failing step`);
}
