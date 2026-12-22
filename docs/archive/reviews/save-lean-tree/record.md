# Review record: the hosted build saves the Lean tree on each push to main

Pull request 391 of gororoba-math, branch `ci/save-lean-tree-on-main`. Tier T3 (a path under `.github/`), read by
`workspace/review_tier.py`.

Readers: `agy` on gemini-4-neon-low and the free `opencode/subq-savant-1.4-free` on `brief.md` at the first head, then
`grok` (grok-4.7, high; the owner's choice) on `brief-later.md` at 89c671a14, then the Advisor. The owner authorized the
`docs/landing.md` edit through the question tool.

## agy, first head

| # | Finding | Disposition |
|---|---|---|
| 1 | The save has no step limit, so a stalled upload uses up the job limit. | Fixed in 89c671a14: `timeout-minutes: 10`. |
| 2 | One entry per push can evict the opam cache or older trees at 10 GB. | Boundary: the entry is 312 MiB (cache listing, 2026-12-22T05:07Z), and each run restores the newest one, which refreshes its access time. The 1973 MiB `lake-` entries of lean-action fill the store. |
| 3 | `lean.yml` saves under the same key at one commit. | Boundary: the second save of a commit leaves the first entry, and `continue-on-error` keeps the job green. |

## Savant, first head

| # | Finding | Disposition |
|---|---|---|
| 1 | The tree size is unmeasured. | Fixed in 89c671a14: 312 MiB, stated in `docs/landing.md`. |
| 2 | `restore-keys` returns the last saved entry, which a rerun can make an older tree. | Fixed in 89c671a14: both texts say "saved last". |
| 3 | A deleted module stays importable from the saved tree. | Refuted by a probe (Lake 5.0.0, Lean 4.35.0): with the object kept and the source deleted, a build of an importer stops with `bad import`, and a build of a root that imports it fails. |
| 4 | A changed `[leanOptions]` restores objects of other options. | Refuted by a probe: changing `autoImplicit` rebuilt both modules. |
| 5 | The save shares the job limit. | Fixed with agy 1. |
| 6 | Archived records say only `lean.yml` saves. | Boundary: a record states its own date. |
| 7 | "reached the former limit" reads as a finished run. | Fixed in 89c671a14. |
| 8 | The comment gives the cache scope as the cause that pull requests do not save. | Fixed in 89c671a14. |

## grok, head 89c671a14

| # | Finding | Disposition |
|---|---|---|
| 1 | A build that passes after minute 90 is cancelled during the save. | Fixed: the build step has 95 minutes, the save 10, the job 110; the setup took 99 s in run 50959177454. |
| 2 | The save of `lean.yml` has no step limit. | Fixed: `timeout-minutes: 10`. |
| 3 | "Only a push to main saves" leaves out the `lean` dispatch. | Fixed: the comment names this job. |
| 4 | "in four jobs" on every push, while two jobs run on pull requests alone. | Boundary: the bullets of those two jobs state their event; the sentence predates this change. |
| 5 | A changed `weak.` linter option leaves restored modules unlinted. | Refuted by a probe: with a warm tree, turning on `weak.linter.unusedVariables` rebuilt the module and `--wfail` failed it, as from a cold tree. |
| 6 | "312 MiB of the 10 GB store" gives a limit as a size. | Fixed: "under a repository limit of 10 GB". |
| 7 | A second save of one commit fails its step. | Boundary, as agy 3. |

## Advisor, head 7c6918259

| # | Point | Disposition |
|---|---|---|
| 1 | `continue-on-error` was assumed to absorb a step timeout. | Settled from the runner source (actions/runner 55f52e579, `src/Runner.Worker/StepsRunner.cs`, lines 328 and 353): a step timeout sets the result `Failed`, and `ApplyContinueOnError` runs after it. No timed-out save was observed. |
| 2 | The Lake probes carry over only when `lean/lakefile.toml` keeps its `weak.` options in the same table. | Confirmed: both sit under `[leanOptions]`, the table of the probes. |
| 3 | The old limit of 100 minutes may stand elsewhere. | Confirmed absent: `git grep` finds it in `quick.yml` alone outside the archive. |
| 4 | The cache listing holds no opam entry before this change. | Recorded: the 2026-12-22T05:07Z listing has one `lean-build-` and six `lake-` entries, so an absent opam entry predates the first save. |
