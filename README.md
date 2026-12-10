# sethl.es proof checker

Checks the Lean proofs uploaded to [sethl.es](https://sethl.es/knights/proof) and reports each
result to the site, where the proof's page shows it ("server-verified", "rejected by the server
check", …). Runs on GitHub Actions every 15 minutes, and on demand.

## How a proof is checked

1. **plan** reads the proofs waiting for a check from
   [`/knights/proof/pending.json`](https://sethl.es/knights/proof/pending.json).
2. **mathlib** makes sure a built Mathlib (the release pinned in `checker/mathlib.json`) is in the
   Actions cache. The first time, it fetches Mathlib's own prebuilt files and confirms every module is
   up to date (`lake build --no-build Mathlib`). Mathlib is never compiled here, and no uploaded code
   has run yet. After that the cache serves every check, so this job just looks it up.
3. **check** gets one fresh VM per proof, with a read-only token and no secrets.
   - `prepare.mjs` downloads the upload and checks its SHA-256 against the site's record. It
     unpacks only the `.lean` files reachable from the main file's imports into a project of ours:
     our `lakefile.toml` and `lean-toolchain`, the site library (`/knights/library/source.json`), and
     the challenge (`/knights/proof/<n>/challenge.lean`, the claim's statement with `sorry`, written
     by the site from the stored claim). The upload's own lakefile and lock file are ignored.
     Imports may come only from Lean, the site library, and one pinned Mathlib release. Nothing
     uploaded runs in this step.
   - For a proof that imports Mathlib, `run.mjs` moves the restored Mathlib into the project and
     confirms every Mathlib module the proof imports is already built. If any isn't, the job fails
     and the proof waits for the next run, rather than compiling Mathlib.
   - `run.mjs` runs [`lake comparator`](https://lean-lang.org/doc/reference/4.37.0-rc1/ValidatingProofs/),
     which builds the upload inside a bubblewrap sandbox. The project is read-only there, `/tmp`
     and home are private, and there is no network. It then exports the proof terms, checks that
     each `rule_i` states exactly the challenge's theorem, allows only Lean's standard axioms, and
     re-checks everything with Lean's kernel. The budget is 45 minutes per proof.
4. **report** runs no uploaded code. It signs each result with `PROOF_CHECK_SECRET` (HMAC-SHA256)
   and posts it to `/api/proofs/<n>/check`. The site records a result only for the file it was
   made from, and only once (the site owner can put a proof back in the queue).

Uploaded text never reaches a shell or a workflow expression. The matrix carries only proof
numbers.

| Result | Meaning |
| --- | --- |
| `verified` | Lean's kernel accepts every theorem, with only `propext`, `Quot.sound` and `Classical.choice`. |
| `native` | The theorems state the claim exactly, but the proof rests on `native_decide`. Comparator can't permit those axioms, so the check stops there (phase 2 re-runs them). |
| `rejected` | It doesn't build, doesn't state the claim, uses another axiom, or the kernel refuses it. |
| `timeout` | Over the budget. |
| `error` | The upload couldn't be set up (bad zip, unknown imports, main file missing, …). |

Each check job writes its timings on the run's summary page (fetching Mathlib, resolving, comparator).

A run that fails for the checker's own reasons (no sandbox, no report, network) reports nothing.
The proof waits for the next run.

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

- **`native_decide`** (phase 2): list each `_native` axiom from the trusted export, check that it
  states exactly `decide p = true`, and re-evaluate `p` in the sandbox (lean/CLAIMS.md §4).
- **`--paranoid`** (independent kernels): their binaries aren't in the toolchain download.
