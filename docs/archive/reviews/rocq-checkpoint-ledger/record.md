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

The commits after 8e01eaf42 change this record alone, so the last reviewer's ruling carries to the head
652bcf9b7 (confirmed 2026-12-23).

Further readers at the top tier: the offer waits for the owner's answer; the hosted round follows it.

## Validation

- `ROCQ_JOBS=1 sh ci/check_rocq.sh --changed` at the fixed head: exit 0 in 17 s, calibration rows included.
- `ci/rocq-declared-axioms.awk` over the 13 tracked sources of `rocq/open/extraction`, `checkpoints` and `tests`: no declaration, so no source meets the renamed roots; `ci/rocq-unchecked-allow.tsv` keys on the path, never the module name.
- `shellcheck -S error ci/check_rocq_changed.sh`: exit 0.
- Not run: the full `ci/check_rocq.sh`, whose `rocq check` of the project-listed modules is the comparison these sources stay outside.
