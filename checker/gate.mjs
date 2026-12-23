// Runs SourceGate.lean: whether the upload's source rules out the ways a
// native_decide axiom could say something its check never showed. Before
// comparator, so before anything uploaded has run: what the gate reads (the
// files, Lean, the built Mathlib and site library) is then still ours.
import { mkdirSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { timed } from './common.mjs';
import { leanPrefix, out, sandboxed } from './sandbox.mjs';

export const GATE = new URL('./SourceGate.lean', import.meta.url).pathname;

/** Reading 60 MB of source takes about 3 minutes; past this in all, it isn't waited for. */
const GATE_MINUTES = 10;

/** The gate's answer: the last line it prints. Null if it gave none. */
export function readAnswer(stdout) {
	try {
		const answer = JSON.parse(stdout.trim().split('\n').pop());
		return typeof answer?.ok === 'boolean' ? answer : null;
	} catch {
		return null;
	}
}

/**
 * Read an upload's modules (paths absolute): SourceGate.lean sorts them into
 * parts, and then each part is read by a Lean process of its own, given what
 * the modules it uses declare. Its last answer: { ok: true }, or a refusal, or
 * null as soon as a step gives none.
 *
 * @param {{ module: string, path: string }[]} modules
 * @param {(command: 'plan' | 'read', input: object) => Promise<object | null>} run one step's answer
 */
export async function readModules(modules, run) {
	const plan = await run('plan', { modules });
	if (!plan?.ok) return plan;
	const declared = {};
	for (const part of plan.parts) {
		const uses = new Set(part.modules.flatMap((m) => m.uses));
		const answer = await run('read', {
			...part,
			declared: Object.fromEntries(Object.entries(declared).filter(([m]) => uses.has(m)))
		});
		if (!answer?.ok) return answer;
		Object.assign(declared, answer.declared);
	}
	// Every module was in a part.
	return modules.every((m) => m.module in declared) ? { ok: true } : null;
}

/**
 * Read the project in work/: { ok: true }, or { ok: false, why }, a clause
 * about the upload ("Search/Table.lean uses the attribute …"). No answer
 * (too slow, a crash) is a refusal too: nothing passes unread.
 *
 * @param {{ module: string, path: string }[]} sources the upload's modules, paths from work/
 */
export async function sourceGate(sources) {
	const t = Date.now();
	const project = resolve('work');
	const prefix = leanPrefix();
	const dir = resolve('native');
	mkdirSync(dir, { recursive: true });
	const spec = join(dir, 'gate.json');
	const env = {
		PATH: `${prefix}/bin:/usr/bin:/bin`,
		LEAN_PATH: out('lake', ['env', 'printenv', 'LEAN_PATH'])
	};
	let r;
	const answer = await readModules(
		sources.map((s) => ({ ...s, path: join(project, s.path) })),
		async (command, input) => {
			writeFileSync(spec, JSON.stringify(input));
			const left = GATE_MINUTES - (Date.now() - t) / 60_000;
			r = sandboxed(join(prefix, 'bin', 'lean'), ['--run', GATE, command, spec], {
				readable: [project, prefix, spec, GATE],
				env,
				minutes: Math.max(0.1, left).toFixed(1)
			});
			return readAnswer(r.stdout);
		}
	);
	timed('source read for the native_decide tier', t);
	if (answer?.ok) return { ok: true };
	if (answer) {
		const path = sources.find((s) => s.module === answer.module)?.path ?? String(answer.module);
		return { ok: false, why: `${path.replace(/^upload\//, '')} line ${answer.line} ${answer.why}` };
	}
	console.log(`no answer from SourceGate.lean (${r.status}): ${r.stderr.slice(-2000)}`);
	return {
		ok: false,
		why:
			r.status === 124 || r.status === 137
				? `its source took over ${GATE_MINUTES} minutes to read`
				: "its source couldn't be read by the checker"
	};
}
