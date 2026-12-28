# The assumption scan over rocq/open sources outside the project file: review record

The branch gives the checkpoints, tests and extraction sources of `rocq/open` the ledger of `rocq/open` in `ci/check_rocq_changed.sh`, so a declared assumption in one of them fails the changed tier. The rules of `workspace/review_tier.py` read tier T3 (a path under `ci/`). Both readers read 3f2ac238f from one brief with four claims.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | 2 findings; it ran `ledger_of` and `check_declared_axioms` under dash on planted sources |
| opencode `opencode-go/subq-savant-1.4-free#high` | `workspace/opencode-redteam.sh --visibility public` | 4 findings, all low; its shell was denied, so it checked by reading |

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy (low) | a source at `rocq/open/extraction/Stdlib/Logic/Classical_Prop.v` declaring `classic` resolved to the library module and matched its ledger line | Fixed: the arm prefixes the reserved root `OpenGororobaExtraction`, with a calibration row for a path below `Stdlib/` |
| 2 | agy, Savant (low) | a checkpoint outside `schur-geometry/` kept its whole path in the module name | Fixed: the arm drops the directory name, with a calibration row for a second directory |
| 3 | agy (low) | `docs/landing.md` said "changed project source" where the scan reads every changed source under `rocq/` | Fixed |
| 4 | Savant (low) | `docs/landing.md` said the ledger holds lines for project-listed modules alone; it also holds `Corelib` and `Stdlib` lines | Fixed |
| 5 | Savant (low) | the planted calibration would pass on an empty ledger | Fixed: an empty copy fails the calibration |
| 6 | Savant (low) | "every tracked source" leaves out the two `.v` files under `ci/` | Fixed: the comment says every tracked source under `rocq/` |

The last reviewer read the findings against the source on 8e01eaf42 and asked for the renamed roots on real sources; with that check below it upheld the six dispositions.

The last reviewer's ruling on rows 1 to 6 stood at 8e01eaf42; rows 7 to 12 below replace the roots of rows 1 and 2.

Further reader (owner's standing choice for this queue, 2026-12-23): `opencode-go/deepseek-v4.1-flash` read the
head 0781ab05c against five claims and reported six findings; its shell was denied, so it checked by reading.

| # | Finding | Disposition |
|---|---|---|
| 7 | dropping the directory name gave two checkpoint directories one module name (the fix of row 2) | Fixed: one arm keys the three directories by the whole path under the reserved root `OpenGororobaOutside`, replacing the roots of rows 1 and 2 |
| 8 | the derived names of the tests and extraction sources are not the names their compile recipes give | Accepted: the name is a key for the ledger lookup, and the comment now says so; a ledger line under the reserved root fails the run, with a calibration on a planted line |
| 9 | a tracked path that git quotes (a tab, a quote, a backslash) fails the export comparison before the assumption scan | No change: `git ls-tree` without `-z` predates the branch, and the run fails closed on such a path |
| 10 | the empty-ledger guard accepted a ledger of blank lines | Fixed: the guard requires a nonblank line |
| 11 | the admission scan of `rocq/open` leaves out the three held extraction sources and a second checkpoint directory | No change here: the scan's scope predates the branch and is outside its mechanism; carried as residual risk in the pull request |
| 12 | `docs/landing.md` said the tier compiles every outside source that names a recompiled module | Fixed: it names the ten sources of `target_compiled` |

The last reviewer read rows 7 to 12 against the source on bc58f8054 and upheld them: the whole-path key, the
reserved-root guard and the two mutations hold, and row 11 stays outside this change. The hosted round follows.

## Validation

- `ROCQ_JOBS=1 sh ci/check_rocq.sh --changed` at the head with rows 7 to 12 resolved: exit 0 in 11 s, calibration rows included.
- Two mutations of the script, each restored: the reserved-root pattern of the ledger guard altered, and the arm's root set to `Stdlib`; the run fails at the matching calibration both times.
- `ci/rocq-declared-axioms.awk` over the 13 tracked sources of `rocq/open/extraction`, `checkpoints` and `tests`: no declaration, so no source meets the reserved root; `ci/rocq-unchecked-allow.tsv` keys on the path, never the module name.
- `shellcheck -S error ci/check_rocq_changed.sh`: exit 0.
- Not run: the full `ci/check_rocq.sh`, whose `rocq check` of the project-listed modules is the comparison these sources stay outside.
