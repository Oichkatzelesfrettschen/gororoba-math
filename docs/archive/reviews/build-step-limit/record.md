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
| 1 | agy, Savant (low); an earlier verifier | the sentence on full builds named "eight `lean` dispatches" and "(386 to 465)" without a unit | Fixed from the run logs: ten successful `lean` runs (one dispatch, seven pushes, two schedules) built 367 to 464 modules, the last module finished at 66.1 to 91.8 minutes of the gate step and the build stage ended at 70.8 to 97.4 |
| 2 | Savant (low) | the workflow comment names a toolchain bump alone where `docs/landing.md` names an evicted tree as well | Fixed |
| 3 | Savant (low) | the setup time "under 3 minutes" names no run | Kept: the job leaves setup 5 minutes (135 - 120 - 10), and `docs/archive/reviews/save-lean-tree/record.md` holds a 99 s setup |
| 4 | Savant (low) | the library has 471 modules at this head, above the stated 465 | Kept: the count is that of the ten runs at their commits, which the sentence now says |
| 5 | Savant (low) | `docs/archive/reviews/save-lean-tree/record.md` still states 95 and 110 | Kept: a dated record keeps its text |
| 6 | Savant (low) | the workflow comment names no run for the 7-minute audit | Kept: `docs/landing.md` names run 51008915208, and the comment points at the measurement in one clause |
| 7 | Savant (low) | nine module times sum past the shortest build step | Kept: the modules build four at a time, as `lean.yml` states; the text gives each module's own wall time |

The last reviewer read both readers' findings against the source on 0f1faea4e and sent row 1 back to the run logs; the figures above are that measurement (`gh run view ID --log` for runs 49707220846, 49716367552, 49736914725, 49762688877, 49915740019, 49933738993, 49961121696, 50019197815, 50106428671 and 51014993728).

The last reviewer read the head dab3af4ad on 2026-12-23 and upheld row 1 on two conditions, both met: the
`lean` and `quick` build jobs run on the same runner label (`ubuntu-26.04`) and build through the same
`ci/check.sh` command, so the full-build timings transfer to the `quick` build step; and the pull-request body
states the ten runs and 367 to 464 modules of this record.

Further reader (owner's standing choice for this queue, 2026-12-23): `opencode-go/deepseek-v4.1-flash` read the
head 49b4a9131 against four claims (the limit arithmetic, the three texts agreeing, the transfer of the `lean`
timings, no stale limit elsewhere) and reported no findings. The hosted round follows.

## Validation

- The margins: 120 - (97.4 + 7) = 15.6 minutes over the slowest full build stage (run 49961121696) with the audit, 120 - 89 = 31 over the slowest `quick` build step, and 3 + 120 + 10 = 133 under the job limit of 135.
- Not run: a full rebuild under the new limit on the hosted runner; the pull request changes no Lean source, so its own build restores the saved tree.
