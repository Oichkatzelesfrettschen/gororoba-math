# The instance workflows twice a week: review record

The branch moves the nightly bytecode run of `k2-instances` and `iso-lift-columns` to Wednesday and keeps the Sunday
run with the checker's own reduction, under the owner's cadence ruling of 2026-12-25 (checks under 45 s on every
push, slower ones nightly, hours-long ones weekly). Tier T3 by `workspace/review_tier.py`; pull request 441.

## Evidence

- Measured, GitHub-hosted, the last eight scheduled runs: `k2-instances` 2499 to 6558 s, `iso-lift-columns` 723 to
  3072 s, all green.
- `actionlint` clean on the five workflows; `sh ci/check.sh --quick` passed; `shellcheck -S error` clean on the
  three edited scripts.
- A scheduled Wednesday run: not run; the first falls on 2026-12-30.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| opencode `opencode-go/iceman-contributor-free` | `workspace/opencode-redteam.sh --visibility public` | first commit: 4 findings; claims 1 to 3 confirmed |
| opencode `opencode-go/deepseek-v4.1-flash#high` | the same, tier-three route, on the fixed head | 1 finding; claims 1, 2, 3 and 5 confirmed |
| agy | not run: its quota is exhausted until 2026-12-26 | |
| the Advisor | last reviewer, on 4d69911ca | 3 findings (rows 6 to 8) |
| Codex | one hosted round on 2f6ea060b | no finding |

Both readers confirmed that each former nightly cron fires on Wednesday alone, that every expression telling the
schedules apart compares the unchanged Sunday string, and that no script reads a verdict of these workflows for
freshness (`ci/main_gate.sh` reads `lean.yml` and `rocq.yml` only).

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | free reader | `AGENTS.md` said the two directories have nightly workflows | Fixed |
| 2 | free reader | `docs/layout.md` said nightly of `iso-lift-columns` | Fixed |
| 3 | free reader | the header of `ci/check_k2_instances.sh` said it runs nightly | Fixed |
| 4 | free reader | the header of `ci/check_iso_lift_columns.sh` said it runs nightly | Fixed |
| 5 | tier-three reader | `docs/landing.md` bounded the stay on `main` at 4 days; Wednesday 11:17 to Sunday 14:43 UTC is 4 days 3 h 26 min | Fixed: the rows say 5 days |
| 6 | the Advisor | the five-day bound covers what the bytecode run catches; a rejection only the pure kernel gives waits for Sunday | Fixed: the rows add 7 days for that case |
| 7 | the Advisor | pins of the edited files in gororoba-quantum and gororoba-open, the cache and the job limits under the new cadence | Checked: no file of either tree holds a pre-change sha256 of an edited file; the one cache restored is the opam switch that the nightly `rocq` run saves; the job limits of 350 and 240 minutes cover the slowest measured runs (6558 s, 3072 s) |
| 8 | the Advisor | `rocq/k2-instances/README.md` said "the weekly schedule" of the pure mode, now one of two weekly runs | Fixed: it says the Sunday schedule |
