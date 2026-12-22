# The hosted build step limit: review record

The branch raises the build step limit of the `quick` workflow from 95 to 120 minutes and the job limit from 110 to 135, and records the measured range in `docs/landing.md`. The rules of `workspace/review_tier.py` read tier T3 (a path under `.github/`). Both readers read 229f1f806 from one brief with three claims.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | 1 finding; it recomputed the margins and ran the grep for the former limits |
| opencode `opencode-go/subq-savant-1.4-free#high` | `workspace/opencode-redteam.sh --visibility public` | 7 remarks, all low; its shell was denied, so it checked by reading |

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy, Savant (low) | the parenthesis "(386 to 465)" of `docs/landing.md` names no unit | Fixed: it reads "386 to 465 modules at their commits" |
| 2 | Savant (low) | the workflow comment names a toolchain bump alone where `docs/landing.md` names an evicted tree as well | Fixed |
| 3 | Savant (low) | the setup time "under 3 minutes" names no run | Kept: the job leaves setup 5 minutes (135 - 120 - 10), and `docs/archive/reviews/save-lean-tree/record.md` holds a 99 s setup |
| 4 | Savant (low) | the library has 471 modules at this head, above the stated 465 | Kept: the count is that of the eight dispatches at their commits, which the fixed parenthesis now says |
| 5 | Savant (low) | `docs/archive/reviews/save-lean-tree/record.md` still states 95 and 110 | Kept: a dated record keeps its text |
| 6 | Savant (low) | the workflow comment names no run for the 7-minute audit | Kept: `docs/landing.md` names run 51008915208, and the comment points at the measurement in one clause |
| 7 | Savant (low) | nine module times sum past the shortest build step | Kept: the modules build four at a time, as `lean.yml` states; the text gives each module's own wall time |

## Validation

- The margins: 120 - (92 + 7) = 21 minutes over the slowest cited full build with its audit, 120 - 89 = 31 over the slowest `quick` build step, and 3 + 120 + 10 = 133 under the job limit of 135.
- Not run: a full rebuild under the new limit on the hosted runner; the pull request changes no Lean source, so its own build restores the saved tree.
