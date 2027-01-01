# Landing

The admission gate, its two tiers, the checks each tier leaves to a later run, and the route to `main`. This text is the
binding expansion of the `AGENTS.md` heading of the same name, moved here verbatim; `AGENTS.md` lists the tasks that need
it. Paths are relative to the repository root.

Edit in a session worktree under `~/worktrees/gororoba-math/<branch>`,
commit, run `sh ci/check.sh`, and `sh ci/check_rocq.sh` when the change
touches `rocq/` or the Rocq scripts, and land by pull request, merged by
merge commit so that an imported history stays, with the review chain of
the workspace guide ("Reviews and merges"). The gate runs in two tiers
(owner, 2026-11-23: the checks of a push stay near ten seconds each and long
checks run nightly, on `main` or by hand; owner, 2026-11-25: a pull request
merges on the quick tier and the full gates catch the rest; owner,
2026-12-24: CI takes at most two minutes, and longer runs are nightly or
weekly).

- No hosted run holds a merge (owner, 2027-01-01). On the head merged with
  `main`, the compute workstation or a cloud machine that is stopped or
  deleted after the run passes the checks of the changed paths:
  `lake build --wfail` for Lean, `sh ci/check_rocq.sh --changed` for Rocq,
  and `sh ci/check.sh --quick` with `ci/check_us_spelling.py` for every
  change. Where GitHub starts it, the `quick` workflow runs on every pull request and every push to `main`, and no job of it compiles a
  proof there: `spelling`, `quick`, `quick-records` and `main-gate` run. The jobs `build` and
  `rocq-changed` run on a manual dispatch alone (`gh workflow run quick.yml
  --ref BRANCH`). A change to a proof is compiled before its merge, by the
  session's local gate run or by that dispatch.
  - `spelling` runs `ci/check_us_spelling.py` on the lines a pull request
    adds and fails on a British variant in prose or source, and on an emoji
    beyond those the change removes, in any file git diffs as text;
    `ci/us_spelling_allow.txt` lists the quoted titles, names and upstream
    identifiers that pass, and in `emoji GLOB` lines the files of upstream
    text and captured output.
  - `quick` runs `sh ci/check.sh --quick=lints` (the shell, Python and
    workflow lints and the signal-trap check) and `quick-records` runs
    `sh ci/check.sh --quick=records` (the headline registry, the claims
    ledger and the generated-file comparisons), no build; the two were one
    step of 38.5 s (measured 2026-12-25) and `sh ci/check.sh --quick` still
    runs both.
  - `build` (dispatch) restores the Lean build tree that a green `lean` run
    on `main` saved last and runs `sh ci/check.sh --build`: the changed
    modules and the modules that import them compile with warnings as errors
    and the axiom audit runs, so a branch compiles what changed since that
    night (the entry of 2026-12-17 is 312 MiB, under a repository limit of
    10 GB). A change that
    rebuilds the `GramSixthRows` modules (a toolchain bump, a change to a
    module they import, an evicted tree) makes this job long: over 32
    successful runs of 2026-12-21 and 22 that rebuilt all nine, the build
    step took 58 to 89 minutes, with each of the nine modules at 413 to
    1067 s. An evicted tree or a toolchain bump compiles every library
    module as well: the ten successful `lean` runs of 2026-12-16 to 22 each
    built every module (367 to 464 at their commits), finished the last one
    66 to 92 minutes into the gate step and reached the end of the build
    stage after 71 to 97, and the audit that follows a build took 7 more in
    run 51008915208, so the slowest leaves 15 minutes. The build step has
    120 minutes and the job 125.
  - `rocq-changed` (dispatch) runs `sh ci/check_rocq.sh --changed` on a branch
    that changes a path the tier reads (`rocq/`, `ci/install_rocq.sh`, the
    Rocq gate scripts and warning lists, the evidence producer, the
    generators of `ci/quantum-sources/` and `ci/delegation-sources/`, a
    `.gitattributes` file). Every run checks the export of `HEAD` against
    its tree, scans the three trees and `rocq/analysis` for `Admitted` and
    `admit`, checks that a changed source under `rocq/` (every such source on
    a full compile) and every source of `rocq/analysis` (where the words
    themselves are rejected, `Admit`, `Checking` and `Declare` with them
    except before a scope, a custom entry or a reduction, since no hosted
    kernel check backs the scan) declares no `Axiom`, `Parameter`,
    `Conjecture`, plural or attribute-prefixed form of them, or top-level
    `Hypothesis`, `Variable` or `Context` that its tree's `kernel-assumptions.txt` omits (the checkpoints, tests
    and extraction sources of `rocq/open` answer to its ledger, whose lines name
    project-listed modules and the library modules they use, so they declare none, and a ledger line
    under their reserved root `OpenGororobaOutside` fails the run), and that no changed
    source switches a kernel check off (`bypass_check`, `Unset Guard
    Checking`, `Unset Positivity Checking`, `Unset Universe Checking`) or
    carries a flag of `ci/rocq-unchecked-patterns.txt` unless
    `ci/rocq-unchecked-allow.tsv` names its path, token and reason (a
    textual check, whose limits sit in `ci/rocq-declared-axioms.awk`;
    `rocq check` stays the authority), runs
    the inventory checks of `ci/check_rocq.sh` that need no compile, and
    calibrates itself. It compiles the changed Rocq sources and the sources
    that import them, with the `_RocqProject` options and the warning-pair
    check, over the objects that the last green `rocq` run on `main` saved,
    and compiles those sources outside the project files that
    `target_compiled` of `ci/rocq_inventory.sh` lists (six checkpoints, three
    tests, one extraction source) and that name a recompiled module. A change to the warning
    parser or its lists, to a project file, a Makefile, the opam ports,
    `ci/install_rocq.sh`, a deleted source, or a missing or foreign saved
    tree compiles every source and runs the warning check without
    `--new-only`. A branch that changes no path the tier reads
    reports skip with its reason (measured times:
    `docs/archive/measurements/rocq-changed-source-tier.md`).
  - `main-gate` runs `sh ci/main_gate.sh`, which fails a pull request
    while the newest Lean or Rocq verdict of `main` is not a success. The
    Lean verdicts are the completed `lean` runs on, and the newest
    non-pending `lean-full-gate` commit status of, each of the last 30
    commits of `main`, the newest of either kind deciding, and `main`
    with none passes the Lean half. The newest nightly `lean` run with a
    verdict must be green as well, or the newest Lean verdict must be green
    on a later commit of `main`, a proper descendant of the nightly run's
    (owner, 2026-12-26). The commits give the order, since a rerun gives an
    old commit a new time. A full gate run off the hosted runner can clear a
    nightly build that failed for memory on the 16 GB runner; the next
    nightly run reads the newer commit there. A green nightly run never
    clears a red full verdict, since it replays nothing. A red run whose
    failed jobs had no runner and no step was never started by GitHub, as
    under an account lock; it is no verdict, and the run before it decides. The Rocq verdict is the latest
    completed `rocq` run of `main` (a cancelled or skipped run is no
    verdict). A pull request whose own head is green in
    both halves passes it, which lets a repair merge. `main` has no branch
    protection, so this check is the whole rule. It runs at pull-request
    events and reads completed runs only: a merge can land while a nightly run
    on `main` is still in progress, and a run that turns red later does
    not re-evaluate the check of an open pull request until that check is
    run again. Its exit 1 holds no merge (owner, 2027-01-01); it names a
    defect of `main` to repair.
- The `lean` workflow runs `sh ci/check.sh --build` on `main` each night over
  the tree of the last green run, saves its own tree, and opens or extends the
  issue of a red gate.
- The full Lean gate, `sh ci/check.sh`, runs on the compute workstation on
  demand, and no scheduled run produces its verdict (owner, 2026-12-18: the
  full Lean gate is not part of regular CI). The nine `GramSixthRows`
  modules peak at 4.0 to 5.6 GB RSS each, about 3.8 GB each once shared
  pages count once, so four built at once nearly fill the 16 GB hosted
  runner, where three runs died; GitHub offers no larger runner free. A
  session that runs the gate on a commit posts the result from the build
  host as the commit status `lean-full-gate`: `gh api
  repos/OWNER/REPO/statuses/SHA -f state=success -f context=lean-full-gate
  -f description=...`, with `state=failure` for a red run. The `lean`
  workflow runs the same script on manual dispatch alone (`gh workflow run
  lean.yml --ref BRANCH`). The `rocq` workflow runs `sh ci/check_rocq.sh`,
  the full Rocq gate: nightly on `main` and on manual dispatch (`gh workflow
  run rocq.yml --ref BRANCH`), a default dispatch in 31 to 102 minutes (six
  hosted runs of 2026-11-27) and the nightly run in about 177. A default
  dispatch sets `ROCQ_CHECK_VM=1`, under which `rocq check` converts
  with the bytecode machine the compiler used; the nightly run, and a
  dispatch with `-f kernel=pure`, re-check with the checker's own reduction
  (owner, 2026-11-23: one certificate re-checks in 73 s against 1,902 s). A
  red run on `main` opens the issue "The lean gate is red on main" or "The
  rocq gate is red on main", or adds a comment to it, and `main-gate` holds
  further merges at the next pull-request event; a red `lean-full-gate`
  status holds them the same way and opens no issue.
- The quick tier leaves these checks to a later run. A change that only one
  of them rejects reaches `main` and turns that run red.

  | Check | Caught by | Stays on `main` at most |
  |---|---|---|
  | Lean compile of a changed module, axiom audit | `lean` nightly run | 24 h |
  | Compile of a changed Rocq source, admission scan | `rocq` nightly run | 24 h |
  | Kernel replay (`ci/replay_modules.lean`) of `main` | no scheduled run; a `lean-full-gate` status posted on demand (about 70 min on the workstation) or a dispatched `lean` run | indefinitely |
  | `rocq check` and the axiom ledgers, bytecode conversion | `rocq` nightly run | 24 h |
  | `vm_compute` certificate that only the pure kernel rejects | `rocq` nightly run | 24 h |
  | K2 instance modules | `k2-instances` weekly runs (Wednesday, Sunday) | 5 days; 7 days for what only the Sunday pure-kernel run rejects |
  | Iso lift column modules | `iso-lift-columns` weekly runs (Wednesday, Sunday) | 5 days; 7 days for what only the Sunday pure-kernel run rejects |
  | Kernel replay evidence calibration (`ci/check_kernel_replay_evidence.sh`) | `rocq` nightly run | 24 h |
  | Mutation harnesses and kernel check of `check-schur-geometry` | `rocq` nightly run | 24 h |
  | Sources held uncompiled (CertiRocq targets) | no run compiles them | indefinitely |
  | Compile, kernel check and axiom ledger comparison of `rocq/analysis` | no scheduled run; `ci/check_rocq_analysis.sh` on demand | indefinitely |
  | Generated-source drift (`ci/check_quantum_sources.sh`, `ci/check_delegation_sources.sh`, `hilbert_cell_certificate.py --check`) | no scheduled run; run them on demand | indefinitely |
  | A stale row of `ci/rocq-warnings/allowed.tsv` after a source change | `rocq` nightly run | 24 h |
  | An unchanged Lean module outside the import closure of a changed one | cannot change; no run is needed | none |

- A pull request that adds a `vm_compute` certificate, or changes `ci/`, a
  workflow, the toolchain or a `_RocqProject`, may be checked on its head
  before the merge: `sh ci/check.sh` on the compute workstation with a
  `lean-full-gate` status posted on the head for a change under `lean/`, a
  dispatch of `rocq.yml` for one under `rocq/`, both for the others. The
  head of a pull request from a fork is pushed by a maintainer to a branch
  of this repository and dispatched there, so code from a fork runs with
  this repository's caches only after a maintainer read it. A dispatch of
  `rocq.yml` with `-f save_objects=true` saves the objects of its branch,
  which a dispatch of `quick.yml` on that branch restores.
- A commit of `main` is fully gated when its newest Lean verdict (a
  `lean-full-gate` status or a dispatched `lean` run) and its `rocq` run are
  green; a record that cites a proof by commit and digest names such a commit.
  No push starts a `rocq` run, so name the commit of a green nightly run, or
  dispatch `rocq.yml` on `main` for the newest one.
