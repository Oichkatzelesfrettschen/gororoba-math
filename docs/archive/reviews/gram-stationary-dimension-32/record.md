# Exact stationary points of the 32-dimensional Gram moment: review record

The branch adds `ci/gram_stationary_dim32.py`, its call in the quick gate and
`lean/GororobaMath/CayleyDickson/GramStationaryPathion.lean`. The rules of
`workspace/review_tier.py` read tier T3 (paths under `ci/` and
`lean/`). The first two readers read 38e2e09fa from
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
| 3 | Codex, hosted round (P1) | the stationary values rested on the Python computation alone, where `docs/statements-and-proofs.md` places a statement of real analysis in Lean | Fixed in 0aaa78814: `exists_stationary_ratio_five` proves that each of the ten values is the ratio of a stationary point |

The last reviewer, the Advisor, read the findings against the source at bbaeb9b7f and upheld both dispositions.

## Validation

- `python3 -I -B -W error ci/gram_stationary_dim32.py --check` and `--self-test`: exit 0.
- Hosted `quick` workflow, which runs both, at 048c92689: success; f9f6a3280 changes one docstring sentence.
- The module compiles at 0aaa78814 under Lean 4.38.0-rc2 with warnings as errors and the linter set of
  `lean/lakefile.toml`, in 1 min 47 s; the ten certificates and one rejected certificate are kernel evaluations.
- Not run: the kernel replay of the full gate `sh ci/check.sh`, which runs on demand on `main`; Rocq, since the
  branch changes no Rocq source.
