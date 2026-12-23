# sethl.es proof checker

Checks the Lean proofs uploaded to [sethl.es](https://sethl.es/knights/proofs) and reports each
result to the site, where the proof's page shows it ("server-verified", "rejected by the server
check", …). Runs on GitHub Actions when the site starts it: one run per proof, a few at a time, smallest file first,
the next starting as each result arrives. Every 6 hours, as a fallback, a shared run checks waiting
proofs if the site isn't starting runs itself.

## How a proof is checked

1. **plan** reads the proofs waiting for a check from
   [`/knights/proofs/pending.json`](https://sethl.es/knights/proofs/pending.json).
2. **mathlib** makes sure a built Mathlib (the release pinned in `checker/mathlib.json`) is in the
   Actions cache. The first time, it fetches Mathlib's own prebuilt files and confirms every module is
   up to date (`lake build --no-build Mathlib`). Mathlib is never compiled here, and no uploaded code
   has run yet. After that the cache serves every check, so this job just looks it up.
3. **check** (in `check-one.yml`, called once per proof) gets one fresh VM per proof, with a
   read-only token and no secrets.
   - `prepare.mjs` downloads the upload and checks its SHA-256 against the site's record. It
     unpacks the upload, laid out as uploaded (data files included), into a project of ours: our
     `lakefile.toml` and `lean-toolchain`, the site library (`/knights/library/source.json`), and
     the challenge (`/knights/proofs/<n>/challenge.lean`, the claim's statement with `sorry`, written
     by the site from the stored claim). The modules are those reachable from the main file's imports,
     each found in whichever source folder holds it. The upload's own lakefile is only read: for its
     source folders, and for which libraries ask for `precompileModules` (their modules get it in
     ours too, so `native_decide` checks run as native code, often hours faster). Our library for
     the site's modules is named `SiteLibrary`, not `Knights`, so that Lake loads it before the
     precompiled code that calls into it. Its lock file is ignored. Our lakefile also sets
     `allowNonModules`: otherwise Lake warns about every file that imports Mathlib without a
     `module` header, repeated once per import path, which came to gigabytes of build output for
     one proof. Imports may come only from Lean, the site library, and one pinned Mathlib release.
     Nothing uploaded runs in this step.
   - For a proof that imports Mathlib, `run.mjs` moves the restored Mathlib into the project and
     confirms every Mathlib module the proof imports is already built. If any isn't, the job fails
     and the proof waits for the next run, rather than compiling Mathlib.
   - For a proof whose source mentions `native`, `run.mjs` then has `SourceGate.lean` read it, before
     anything uploaded has run (see "What a native_decide proof may use"). Its answer matters only to
     the `native_decide` tier below.
   - `run.mjs` runs [`lake comparator`](https://lean-lang.org/doc/reference/4.37.0-rc1/ValidatingProofs/),
     which builds the upload inside a bubblewrap sandbox. The project is read-only there, `/tmp`
     and home are private, and there is no network. It then exports the proof terms, checks that
     each `rule_i` states exactly the challenge's theorem, allows only Lean's standard axioms, and
     re-checks everything with Lean's kernel. The budget is 3 hours per proof (see "Longer
     checks" below). Its `--json` report holds the whole output of every step, the upload's
     build log among them, which for a big proof can be more than a gigabyte. So the report goes
     to a file, and `clip.mjs` reads it back with each long output cut to its start and end, plus
     the error lines from the part left out. While comparator runs, the log shows memory, swap
     and disk every 5 minutes. The job adds 16 GB of swap on the runner's spare disk first, so a
     check that needs more than the runner's 16 GB of memory runs slower rather than dying. If
     memory and swap still run low (under 2 GB left between them), `run.mjs` stops comparator and
     the proof gets "couldn't be server-checked" saying so, rather than the runner dying hours in
     with nothing reported. `judge.mjs` tells a build that fails on the proof (Lean's errors, a
     bad import, a panic) from one that was killed (Lean's exit code 137) or just stopped without
     an error from Lean or Lake (Lake itself killed): those too are "couldn't be server-checked",
     not a rejection.
   - If comparator stopped only on `native_decide` axioms, `native.mjs` finishes the check:
     `SourceGate.lean` must have passed the upload's source; the proof is exported again in the
     sandbox; `NativeAudit.lean` (with the toolchain's own export parser) lists every axiom the
     theorems rest on, each of which must be a standard one or a `native_decide` axiom stating
     exactly `decide p = true`; and `leanchecker` replays the whole export in the kernel, in the
     sandbox. Up to an hour each for the export and the replay.
4. **report** (also in `check-one.yml`) starts as soon as that proof's check ends, on another fresh
   VM that runs no uploaded code. It signs the result with `PROOF_CHECK_SECRET` (HMAC-SHA256) and
   posts it to `/api/proofs/<n>/check`, so a run's results reach the site one by one, not when the
   slowest check ends. The site records a result only for the file it was
   made from, and only once (the site owner can put a proof back in the queue).

Uploaded text never reaches a shell or a workflow expression. The matrix carries only proof
numbers.

| Result | Meaning |
| --- | --- |
| `verified` | Lean's kernel accepts every theorem, with only `propext`, `Quot.sound` and `Classical.choice`. |
| `native` with a count | Passed with `native_decide`: the theorems state the claim exactly, the kernel accepts everything, and the only axioms beyond the standard three are the N `native_decide` checks, which ran as compiled code when the proof was built. Trusts Lean's compiler. |
| `native` without a count | It rests on `native_decide`, but its files rule out trusting those checks (see above). |
| `rejected` | It doesn't build, doesn't state the claim, uses another axiom, or the kernel refuses it. |
| `timeout` | Over the budget. |
| `error` | The upload couldn't be set up (bad zip, unknown imports, main file missing, …). |

Each check job writes its timings on the run's summary page (fetching Mathlib, resolving, comparator).

A run that fails for the checker's own reasons (no sandbox, no report, network) reports nothing.
The proof waits for the next run.

## What a native_decide proof may use

`native_decide` runs a check as compiled code, then adds an axiom saying it passed. Nothing about that
axiom shows where it came from, or that the code that ran is the code the theorem is about, and Lean
gives a file several ways to break either: declaring the axiom itself, running a metaprogram, or giving
a function other compiled code than its definition. The kernel sees none of that.

`SourceGate.lean` reads each uploaded file with Lean's own parser, in the environment it will be built
in, and goes by the lists at the top of the file:

- **commands:** the ordinary ones. Not `axiom`, `unsafe`, `meta`, `elab`, `#eval`, `run_cmd`,
  `initialize`, `simproc`, …;
- **attributes:** the usual ones. Not `implemented_by`, `extern`, `export`, `init` or `csimp`. A
  `csimp` lemma swaps in other code on the strength of a proof, and that proof can rest on an axiom
  that never shows among the theorem's own;
- **options:** the usual ones. Not `compiler.*`, `debug.*` or `interpreter.*`;
- **syntax:** `notation`, and macros that are only a quotation, so that what they expand to is in view;
  `local` if another uploaded file imports theirs. Not files with a `module` header;
- **names:** nothing from Lean's metaprogramming (`Lean.addDecl`, `MetaM`, …);
- **terms and tactics:** any but those that run code they are given (`run_tac`, `by_elab`, `eval%`, …).

All but the last are lists of what may pass, so a command, attribute or option new to it is refused.
Terms and tactics are far too many for that: the ones to refuse were found by searching the pinned Lean
and Mathlib for what evaluates its input (`evalTerm`, `evalExpr`, `evalDecl`). **Search again when
either release changes.** The rule on names stands behind it: without them, there is nothing harmful
such a term could be given.

Files that bring in the same modules from outside the upload are read by one Lean process, and each further
set of modules gets a process of its own (`gate.mjs`). In one process, Lean would copy all of Mathlib into
memory again for every set after the first: 17 GB for one upload whose files import different things.

A refused proof gets `native` without a count, and a note naming the file, the line and the reason. If
an honest proof trips on something harmless, add it to the list, after checking that it can't run code
while a file is built or change what a definition compiles to.

The tests need only Lean on the path:

```sh
node --test checker/*.test.mjs
```

## Longer checks

The site owner can allow one proof a longer check from its page: 4, 5 or 5½ hours for all of it
(comparator, then the native_decide tier), instead of 3 hours plus up to two. GitHub stops any job
at 6 hours, setup included, so 5½ hours is the most.

- The proof is listed in `pending.json` with `budgetMinutes`. Shared runs leave it alone; the site
  starts its run (the workflow's `proof` input, titled "check proof #N", like every proof's) at once,
  outside the few it keeps going for the other proofs, so its hours hold up none of them.
- The site's "stop the check" records the check as stopped and cancels that run by its title; nothing
  else is affected. (Cancelling it here on GitHub instead leaves the proof waiting, and the site
  starts it again within 2 hours.)
- Every result carries the budget it was checked with, and the site records it only if the proof
  still has that budget. A default check's result can't land on a proof given a longer check since.

## Setup

1. Make this a **public** repository: Actions minutes are free there, and the site's private
   source never shares a machine with uploaded code.
2. Make a secret, and give the same value to the repository and to the site's Worker:

   ```sh
   node -e "console.log(require('crypto').randomBytes(32).toString('hex'))"
   ```

   - here: Settings → Secrets and variables → Actions → New repository secret, named
     `PROOF_CHECK_SECRET`;
   - the site: `npx wrangler secret put PROOF_CHECK_SECRET`.
3. Run the workflow once by hand (Actions → check proofs → Run workflow) and read its log.

GitHub pauses scheduled workflows in a repository with no activity for 60 days. Re-enable it from
the Actions tab if that happens.

## Not yet

- **Re-running `native_decide` checks** from the kernel-checked definitions alone. The longest take
  hours as native code already, and wouldn't fit in a job a second time.
- **`--paranoid`** (independent kernels): their binaries aren't in the toolchain download.
