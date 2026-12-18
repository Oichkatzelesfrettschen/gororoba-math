# Review record: main-gate reads the workstation lean-full-gate status

Pull request 362 of gororoba-math, branch `ci/lean-full-gate-status`. Tier T3 (CI semantics and a rule's meaning), read by `workspace/review_tier.py`.

Reviewers, per the owner's ruling of 2026-12-18 (codex out of usage until 2026-12-21, so no codex reader and no hosted `@Codex review` round): `agy` on gemini-4-neon-low through the adversarial-review run script, the free `opencode-go/subq-savant-1.4-free` reader through `workspace/opencode-redteam.sh`, and the Advisor last. The owner declined a further reader through the question tool. Both readers read one brief, `brief.md` beside this file, on head 81e070a45; Savant read the worktree while 9c2536c5f landed and reviewed that head.

## agy (gemini-4-neon-low), head 81e070a45

| # | Finding | Disposition |
|---|---|---|
| 1 | The quick `build` job loses its cache producer once `lean.yml` runs on dispatch alone. | Survives as documented risk: `AGENTS.md` ("Landing", `build`) and the `quick.yml` restore comment state that the tree ages and that a rebuild of the GramSixthRows modules can starve the job. The tree that green run 50106428671 saved holds them. |
| 2 | The 30-commit status window and the unbounded run list disagree: after 30 commits the red 2026-12-17 run outlives the green status. | Fixed in 9c2536c5f: lean runs count only on the commits of the window; self-test case `run-outside-window`, mutant `m_no_window` fails it. |
| 3a | `green_on_head` passes a non-numeric count. | Fixed in 9c2536c5f, then superseded: the head's rocq check reads the newest run's conclusion (case `rocq-head-none`). |
| 3b | A head's older green lean run masks a newer red status. | Fixed in 9c2536c5f: the head takes its newest Lean verdict; case `head-status-newer-red`, mutant `m_head_status_ignored`. |
| 4 | Stale `quick.yml` header, the dispatch advice for `lean/` changes, the pending-status omission; the workspace table. | Fixed in 9c2536c5f (header, dispatch advice, "non-pending"). Boundary: the workspace guide and `workspace/reference.md` live in gororoba-infrastructure; the edit goes to that repository's session. |

## Savant (opencode-go/subq-savant-1.4-free), head 9c2536c5f

| # | Finding | Disposition |
|---|---|---|
| 1 | A rerun of an old failed run outside the window is discarded. | Refuted: a run on a commit outside the last 30 is a verdict on that commit, not on the current `main`; the window is the design agy's finding 2 asked for. |
| 2 | A red verdict 31 commits back is forgotten. | Boundary: a repair merge brings the head's own green status into `main`'s history (merge commits keep the head as a parent, and `commits?sha=main` lists it), so a red `main` leaves the window only after a green verdict entered it. A commit with no verdict is no verdict, by the owner's ruling. |
| 3 | The head's rocq half accepts any old success. | Fixed: `head_rocq_green` reads the newest completed rocq run of the head with a verdict; mutant `m_rocq_head_any` fails the self-test. |
| 4 | Status order and pagination are assumed. | Refuted for the order: docs.github.com/en/rest/commits/statuses, "List commit statuses for a reference" (read 2026-12-18): "Statuses are returned in reverse chronological order. The first status in the list will be the latest one." Boundary for pagination: no workflow of this repository posts commit statuses (Actions report check runs), so a commit holds far fewer than 30. |
| 5 | A pending status falls back to an older verdict. | Boundary: a pending status is no verdict by design; the poster sets success or failure when the run ends. |
| 6 | At one timestamp a green line sorts above a red one. | Fixed: `newest` sorts time descending, then state ascending, so error and failure precede success; case `same-second`, mutant `m_tie_green`. |
| 7 | Guide and comment text diverge (run window wording, "fully gated", build-tree comments, red status and the issue). | Fixed: "runs on, and statuses of, each of the last 30 commits", "newest Lean verdict" in the fully-gated line, the two `quick.yml` comments, and "opens no issue". The 70-minute figure is the measured gate run at 974fc379f (23:04 to 00:11 UTC on 2026-12-17). |
| 8 | Readers of `lean.yml` degrade without turning wrong. | Survives as documented (agy 1). |
| 9 | Permissions read correctly. | Confirmed by measurement: the hosted `main-gate` job passed on 81e070a45 in 14 s. |
| 10 | Every read failure is guarded. | Agrees with the self-test cases `fail-read-*`, `fail-head-*` and `empty-main`. |
| 11 | `VAR=x function` leaves export unspecified in POSIX. | Fixed: each self-test case runs the script as a child process, `CASE=... sh "$0"`, where the assignments are exported by definition. |

## Advisor (last reader), head aaa4720de

| # | Point | Disposition |
|---|---|---|
| 1 | Read the hosted checks on the final head before merge. | Done before the merge: see the pull request checks. |
| 2 | The guide made every `lean/` landing run and post the 70-minute gate, against the owner's "not part of regular CI". | Fixed: the gate runs on demand, a session that runs it posts the status, and the gap table reads "no scheduled run; indefinitely". |
| 3 | Confirm the free-runner sizes on GitHub's own page. | Done: docs.github.com/en/actions/reference/runners/github-hosted-runners (read 2026-12-18) lists 16 GB for Linux x64 and arm64 public-repository runners and offers larger runners only on the Team and Enterprise Cloud plans. |
| 4 | "About 22 GB" sums RSS that counts shared pages more than once. | Fixed: system memory in use peaked at 36.2 GB over a 2.2 GB idle baseline with all nine modules building, about 3.8 GB each, so four take about 15 GB on the 16 GB runner; the guide, `lean.yml` and the pull-request body carry the corrected figure. |
| 5 | The nightly trigger on `main` fires at 09:17 UTC and would post a red run newer than the status. | The merge lands before 09:17 UTC on 2026-12-18. |

## Validation on the final head

- `sh ci/main_gate.sh --self-test`: 21 cases pass; six mutants (oldest-first order, green on a tie, no window, Lean half always passing, head status ignored, any rocq run on the head) each fail it. Run on the compute workstation.
- `shellcheck ci/main_gate.sh` at default severity: clean.
- Live read from the build host against the repository with the head of pull request 358: `lean on main: 2026-12-18T03:04:21Z success status of 974fc379f...`, `rocq.yml on main: success`, exit 0.
- `sh ci/check.sh --quick` on the compute workstation and the hosted `quick` workflow: see the pull request.
