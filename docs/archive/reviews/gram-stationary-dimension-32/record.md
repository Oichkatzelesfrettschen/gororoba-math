# Exact stationary points of the 32-dimensional Gram moment: review record

The branch adds `ci/gram_stationary_dim32.py` and its call in the quick gate. The rules of
`workspace/review_tier.py` read tier T3 (a path under `ci/`). The first two readers read 38e2e09fa from
one brief that hands them the pull request's text as the claims and the ways to refute it. The further reader read 048c92689 from the same brief
with the finding and its disposition.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | no findings |
| opencode `opencode-go/subq-savant-1.4-free#high` | `workspace/opencode-redteam.sh --visibility public` | 1 finding, low |
| opencode `opencode-go/iceman-contributor-free` (the route has no `high` variant) | same script | no new findings; it confirmed the fix of row 1 |

The further reader follows the owner's standing choice of 2026-12-23: the OpenCode Go free row first, then the
other free rows.

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | Savant (low) | the docstring said "three fractional points" where the list holds four points at three values | Fixed in d329bdc7a |
| 2 | author | "the three fractional values" left out 304/5, a fourth fractional value with an integer point | Fixed in f9f6a3280: the sentence names the values whose points came from the search |

The last reviewer, the Advisor, read the findings against the source at bbaeb9b7f and upheld both dispositions.

## Validation

- `python3 -I -B -W error ci/gram_stationary_dim32.py --check` and `--self-test`: exit 0.
- Hosted `quick` workflow, which runs both, at 048c92689: success; f9f6a3280 changes one docstring sentence.
- Not run: Lean and Rocq; the branch changes no proof source.
