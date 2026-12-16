// Reads comparator's JSON report from a file, shortening its long strings.
//
// `lake comparator --json` keeps the whole output of every step it runs (the
// upload's build log, for one) and prints it all in its report at the end.
// For a big proof that is hundreds of megabytes or more: past what one
// JavaScript string can hold (about 512 MB), and far more than a verdict
// needs. So the report goes to a file, and each string in it longer than
// KEEP_START + KEEP_END bytes is cut to its start and end, with a note saying
// how much was left out and the error lines from the part left out (what
// judge.mjs looks for). The result is JSON again, small enough to parse.
//
// It works on the JSON text byte by byte, without parsing: a string's bytes
// are kept or dropped whole, never splitting an escape (\n, \uXXXX) or a
// UTF-8 character, so what it keeps is still valid JSON.
import { closeSync, openSync, readSync } from 'node:fs';

/** The bytes kept from a long string's start, and from its end. */
export const KEEP_START = 16 * 1024;
export const KEEP_END = 16 * 1024;
/** At most this many error lines from a string's left-out middle, each cut to LINE_MAX bytes. */
export const MAX_LINES = 20;
const LINE_MAX = 2000;

const QUOTE = 0x22;
const BACKSLASH = 0x5c;

/**
 * A line of a build log that judge.mjs reports: one of Lean's errors at a
 * file position, Lake's word that Lean stopped without one ("Lean exited with
 * code 137"), or the module Lake was building when a job failed ("✖ [5/6]
 * Building X").
 */
export const isErrorLine = (line) =>
	(/\.lean:\d+:\d+:/.test(line) && /error/i.test(line)) ||
	/Lean exited with code \d+/.test(line) ||
	/^✖ \[\d+\/\d+\] /.test(line);

/** JSON string text (escaped, without quotes) for `text`. */
const escaped = (text) => JSON.stringify(text).slice(1, -1);

/**
 * Escaped JSON string text back to text, or null if it isn't whole (a line
 * cut at LINE_MAX may end inside an escape: then without its last bytes).
 */
function unescaped(bytes) {
	const s = Buffer.from(bytes).toString('utf8');
	for (let cut = 0; cut <= 6 && cut < s.length; cut++) {
		try {
			return JSON.parse(`"${s.slice(0, s.length - cut)}"`);
		} catch {
			// try without the last few characters
		}
	}
	return null;
}

/**
 * A clipper fed the report's bytes in chunks (`push`), then `end()`:
 * { text, bytes, clipped } — the shortened JSON text, the report's size in
 * bytes, and how many strings were shortened.
 */
export function clipper({ keepStart = KEEP_START, keepEnd = KEEP_END, maxLines = MAX_LINES } = {}) {
	const out = []; // Buffers
	let bytes = 0;
	let clipped = 0;

	let inString = false;
	let escape = false; // the last byte was an unescaped backslash
	let hex = 0; // hex digits of a \uXXXX still to come
	// The string being read: its start, then (once that is full) its end in a ring.
	const start = Buffer.alloc(keepStart + 8); // a character or escape is at most 6 bytes
	let startLength = 0;
	let inMiddle = false;
	const ring = new Uint8Array(keepEnd);
	const unitStart = new Uint8Array(keepEnd); // 1 where a byte starts a character or an escape
	let ringPos = 0;
	let ringFilled = 0;
	let dropped = 0;
	// Lines of the string's middle (lines end at a \n escape), for Lean's error lines.
	let line = new Uint8Array(LINE_MAX);
	let lineLength = 0;
	let errorLines = [];
	let errorSeen = new Set();

	function beginString() {
		inString = true;
		escape = false;
		hex = 0;
		startLength = 0;
		inMiddle = false;
		ringPos = 0;
		ringFilled = 0;
		dropped = 0;
		lineLength = 0;
		errorLines = [];
		errorSeen = new Set();
	}

	function endLine() {
		if (errorLines.length >= maxLines) return;
		const text = unescaped(line.subarray(0, lineLength));
		if (text !== null && isErrorLine(text) && !errorSeen.has(text)) {
			errorSeen.add(text);
			errorLines.push(text);
		}
	}

	function endString() {
		// Copied: `start` is used again for the next string.
		out.push(Buffer.from([QUOTE]), Buffer.from(start.subarray(0, startLength)));
		if (!ringFilled) return out.push(Buffer.from([QUOTE]));
		// The ring's oldest byte, then forward to the first that starts a character.
		let from = ringFilled < keepEnd ? 0 : ringPos;
		let skipped = 0;
		while (skipped < ringFilled && !unitStart[(from + skipped) % keepEnd]) skipped++;
		const left = dropped + skipped;
		if (left > 0) {
			clipped++;
			const size = left >= 1e6 ? `${(left / 1e6).toFixed(1)} MB` : `${left} bytes`;
			const intro = errorLines.length ? '; the error lines from it:' : '';
			const lines = errorLines.map((l) => `${l}\n`).join('');
			out.push(
				Buffer.from(escaped(`\n… [${size} of this output left out by the checker${intro}]\n${lines}…`))
			);
		}
		const tail = Buffer.alloc(ringFilled - skipped);
		for (let i = 0; i < tail.length; i++) tail[i] = ring[(from + skipped + i) % keepEnd];
		out.push(tail, Buffer.from([QUOTE]));
	}

	function push(chunk) {
		bytes += chunk.length;
		let plainFrom = inString ? -1 : 0; // where a run of bytes outside strings began
		for (let i = 0; i < chunk.length; i++) {
			const b = chunk[i];
			if (!inString) {
				if (b === QUOTE) {
					out.push(Buffer.from(chunk.subarray(plainFrom, i)));
					plainFrom = -1;
					beginString();
				}
				continue;
			}
			// In a string: does this byte start a character or an escape?
			let isStart = 0;
			let lineEnd = false;
			if (hex > 0) hex--;
			else if (escape) {
				escape = false;
				if (b === 0x75) hex = 4; // \u
				else if (b === 0x6e) lineEnd = true; // \n
			} else if (b === BACKSLASH) {
				escape = true;
				isStart = 1;
			} else if (b === QUOTE) {
				inString = false;
				endString();
				plainFrom = i + 1;
				continue;
			} else if ((b & 0xc0) !== 0x80) isStart = 1;

			if (!inMiddle && startLength >= keepStart && isStart) inMiddle = true;
			if (!inMiddle) {
				start[startLength++] = b;
				continue;
			}
			if (ringFilled === keepEnd) dropped++;
			else ringFilled++;
			ring[ringPos] = b;
			unitStart[ringPos] = isStart;
			ringPos = (ringPos + 1) % keepEnd;
			if (lineEnd) {
				lineLength = Math.max(0, lineLength - 1); // the \ of this \n
				endLine();
				lineLength = 0;
			} else if (lineLength < LINE_MAX) line[lineLength++] = b;
		}
		if (plainFrom >= 0 && plainFrom < chunk.length) out.push(Buffer.from(chunk.subarray(plainFrom)));
	}

	function end() {
		if (inString) endString(); // a cut-off report: JSON.parse will say so
		return { text: Buffer.concat(out).toString('utf8'), bytes, clipped };
	}

	return { push, end };
}

/** comparator's report from `path`, its long strings shortened: { text, bytes, clipped }. */
export function readClipped(path, options) {
	const c = clipper(options);
	const fd = openSync(path, 'r');
	try {
		const buf = Buffer.alloc(16 << 20);
		let n;
		while ((n = readSync(fd, buf, 0, buf.length, null)) > 0) c.push(buf.subarray(0, n));
	} finally {
		closeSync(fd);
	}
	return c.end();
}
