# The quick checks as two jobs: review record

The branch gives `ci/check.sh` the modes `--quick=lints` and `--quick=records`, the two halves of `--quick`, and
runs each in a job of the `quick` workflow, under the owner's cadence ruling of 2026-12-25 (checks under 45 s on
every push). Tier T3 by `workspace/review_tier.py`; pull request 442.

## Evidence

- Measured, GitHub-hosted, two green runs of 2026-12-25 before the change: the one step took 38.5 s of a 44 to
  50 s job. On the first head of the pull request: `quick` 28 s, `quick-records` 31 s.
- `sh ci/check.sh --quick=lints`, `--quick=records` and `--quick` exit 0 with 7, 23 and 29 output lines;
  `--quick=bogus` exits 2; `sh -n`, `shellcheck -S error` and `actionlint` are clean.
- The job `quick-records` installs no lint tool and passed.
- `sh ci/check.sh --build` and the full gate: not run; with no part named every added guard is true.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| opencode `opencode-go/deepseek-v4.1-flash#high` | `workspace/opencode-redteam.sh --visibility public`, tier-three route | no finding; six claims confirmed, the third by a trace of the records half that ran none of shellcheck, ruff and actionlint |
| agy | not run: its quota is exhausted until 2026-12-26 | |
| the Advisor | last reviewer, on 572b7137c | no defect in the diff; 3 checks (rows 1 to 3) |

## Dispositions

| # | Source | Finding | Disposition |
|---|---|---|---|
| 1 | Advisor | the hand-written job `quick-records` may differ from `quick` in job-level keys, and a job may need `quick` | checked: both carry the same runner, time limit and checkout pin; the workflow holds no `needs:` |
| 2 | Advisor | a reader of the check name outside the repository | checked: the workspace guides name the `quick` workflow, never the job |
| 3 | Advisor | the pull-request body counts three guards and marks the tool-free run as not run | fixed: four guards (the ruff pin, the lints, the records, actionlint), and the run is cited |
