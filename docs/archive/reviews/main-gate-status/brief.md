# Brief: gororoba-math PR 362, "ci: main-gate reads the workstation lean-full-gate status"

Read first: <workspace AGENTS.md>, then <worktree of ci/lean-full-gate-status>/AGENTS.md ("Landing"). Work read-only: change no file except your report; never commit, push, stash, post to GitHub, call `gh api` with -f/-X or any write method, submit to a provider or start a cloud resource; spawn no subagents. You may run git, sh, shellcheck, rg and read-only `gh` calls (run list, api GET) against the repository Oichkatzelesfrettschen/gororoba-math; keep each computation under 5 minutes, in a scratch directory outside every repository (mktemp -d).

Material: the worktree <worktree of ci/lean-full-gate-status> on branch ci/lean-full-gate-status, head 81e070a45; read the change with `git -C <worktree of ci/lean-full-gate-status> diff origin/main...HEAD`. Files: ci/main_gate.sh (new), ci/check.sh (one line), .github/workflows/quick.yml (main-gate job), .github/workflows/lean.yml (triggers), AGENTS.md ("Landing").

Context: the hosted lean workflow (16 GB runner) died on main at 974fc379f three times about 18 to 24 minutes in on a runner shutdown signal. Measured on the compute workstation (ps RSS every 30 s): the nine GramSixthRows0..8 modules peak at 3968 to 5626 MB each and build 575 to 777 s. The owner decided (2026-12-18) that the full Lean gate leaves regular hosted CI and runs on the workstation, with a commit status posted from the build host for this merge. A status `lean-full-gate` = success was posted on 974fc379f at 2026-12-18T03:04:21Z.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. ci/main_gate.sh holds a pull request (exit 1) whenever the newest Lean verdict of main is not a success, where the Lean verdicts are completed non-cancelled, non-skipped lean.yml runs on main and the newest non-pending lean-full-gate status of each of the last 30 commits of main, ordered by timestamp. Status: computed (self-test). Support: ci/main_gate.sh lean_verdict and gate; `sh ci/main_gate.sh --self-test`. Falsifier: an input where an older verdict decides, or where a red verdict newest still exits 0.
2. Every failed or empty read holds the merge: a failing gh call in any of the four read paths makes the script exit 1, never 0. Status: computed (self-test cases fail-read-*, empty-main). Falsifier: a gh failure path (including partial output, a non-JSON body, rate limiting, a function invoked inside command substitution where set -e does not apply) that leads to exit 0.
3. A head whose own lean.yml run or newest lean-full-gate status is green, and whose rocq.yml run is green, passes while main is red. Status: computed. Falsifier: a red main where such a head exits 1, or a head green in one half alone that exits 0.
4. The jq expressions select what the comments say against the live GitHub API shapes (run list JSON fields updatedAt/conclusion/url; commit statuses fields context/state/updated_at, newest first). Status: measured (live read on 2026-12-18 printed "lean on main: 2026-12-18T03:04:21Z success status of 974fc379f..." and exit 0). Falsifier: an API shape or ordering that differs, e.g. statuses not newest-first, timestamps in differing formats that break the lexical sort.
5. The quick.yml main-gate job has the permissions it needs (actions: read, contents: read, statuses: read) and no more, and runs the script from the checkout. Status: hypothesis until the hosted run. Falsifier: a 403 or a missing permission in GitHub's documented scopes for these endpoints.
6. Removing the push and schedule triggers of lean.yml leaves every other reader of lean.yml consistent: the quick workflow's build job (restores the tree a green lean run on main saved), the issue report step, AGENTS.md text, any other workflow or script naming lean.yml. Status: hypothesis. Falsifier: a reader that depends on push or nightly lean runs and now silently degrades.
7. AGENTS.md ("Landing") describes the new behavior accurately and keeps every other statement true. Status: hypothesis. Falsifier: a sentence that contradicts ci/main_gate.sh or the workflows.

## Questions to answer

- Fail-open surfaces: main with no Lean verdict passes by design (owner ruling). Name any other path to exit 0 that the design did not intend.
- Is the 30-commit window a correctness problem (e.g., a red status 31 commits back that should still hold)?
- Shell portability: POSIX sh constructs, quoting of the jq program inside double quotes in newest_status, the here-doc stub, traps (the repository's ci/check_signal_traps.sh rule).
- Defects in code, comments or guide text, with file:line.
- Conjecture where nothing is posited: a simpler mechanism that meets the same owner ruling, with its falsifier.

Report ranked by consequence, every claim tied to a file:line, a command with its output, or a doc citation, each marked proved, computed, measured or hypothesis. Print it as your answer, under 150 lines.
