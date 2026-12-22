// Running Lean's tools ourselves, apart from comparator: in the project, and
// in a sandbox like comparator's.
import { spawnSync } from 'node:child_process';
import { closeSync, openSync } from 'node:fs';

/** What a command prints, run in work/. Throws if it fails. */
export function out(cmd, args) {
	const r = spawnSync(cmd, args, { cwd: 'work', encoding: 'utf8' });
	if (r.status !== 0) throw new Error(`${cmd} ${args.join(' ')} failed: ${r.stderr}`);
	return r.stdout.trim();
}

/** The toolchain's folder. */
export const leanPrefix = () => out('lean', ['--print-prefix']);

/**
 * Run a command in a bubblewrap sandbox like comparator's: the file system
 * read-only, home directories hidden except what is bound back read-only, no
 * network, a fresh /tmp. Standard output goes to `stdoutFile` if given.
 */
export function sandboxed(cmd, args, { readable, env, stdoutFile, minutes }) {
	const fd = stdoutFile ? openSync(stdoutFile, 'w') : 'pipe';
	const bwrap = [
		'--ro-bind', '/', '/',
		'--tmpfs', '/home', '--tmpfs', '/root', '--tmpfs', '/run/user', '--tmpfs', '/tmp',
		'--dir', '/tmp/home', '--dev', '/dev', '--proc', '/proc', '--clearenv',
		...readable.flatMap((p) => ['--ro-bind', p, p]),
		'--tmpfs', '/run', '--tmpfs', '/var',
		...Object.entries({ ...env, HOME: '/tmp/home' }).flatMap(([k, v]) => ['--setenv', k, v]),
		'--unshare-all', '--die-with-parent', '--new-session', '--chdir', '/tmp',
		'--', cmd, ...args
	];
	const r = spawnSync('timeout', ['--kill-after=30', `${minutes}m`, 'bwrap', ...bwrap], {
		stdio: ['ignore', fd, 'pipe'],
		encoding: 'utf8',
		maxBuffer: 16 << 20
	});
	if (stdoutFile) closeSync(fd);
	return { status: r.status, stdout: stdoutFile ? '' : r.stdout, stderr: r.stderr ?? '' };
}
