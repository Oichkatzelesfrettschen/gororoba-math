# The 488-multiplication 32D Cayley-Dickson product: review record

The branch adds one Rocq module, its registration and a comparison with the Rust function it mirrors. The rules of
`workspace/review_tier.py` read tier T3 (paths under `rocq/` and `ci/`). The first two readers read 41d8329e6
from one brief that hands them the pull request's text as the claims and the ways to refute it. The further reader read
319fe572b from the same brief with the findings and their dispositions.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | no findings |
| opencode `opencode-go/subq-savant-1.4-free#high` | `workspace/opencode-redteam.sh --visibility public` | 3 findings; static read, its shell was denied |
| opencode `opencode-go/iceman-contributor-free` (the route has no `high` variant) | same script | 1 finding; rows 1 to 3 checked against the source |

The further reader follows the owner's standing choice of 2026-12-23: the OpenCode Go free row first, then the
other free rows.

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | Savant | the module mirrors `Trigintaduonion::mul_optimized` of gororoba-open without a comparison under `ci/` | Fixed in 76a7636f2: `ci/compare_trigintaduonion_cariow.sh`, listed in both places of `docs/statements-and-proofs.md` |
| 2 | Savant | the pull-request text cites a hosted run on an earlier head | Fixed in the pull-request text |
| 3 | Savant | the claims ledger has no row for the 32D product | Boundary: a row needs a claim in gororoba-open and a move of its pin in `ci/claims/expected-sources.tsv` |
| 4 | Iceman | `r16_basis 16` is the zero vector, so the control's operands are not basis operands | Refuted: the operands are 32D vectors with zero low halves, (0, e_1) = e_17 and (0, e_2) = e_18, both basis elements |

The last reviewer, the Advisor, read the findings against the source at 319fe572b and upheld the four dispositions, the
refutation of row 4 included. It asked for the entry in the prose list of comparisons and for the sha256 of the Rust
files in place of a commit; both are in the commit of this record.

## Validation

- `GOROROBA_OPEN=PATH sh ci/compare_trigintaduonion_cariow.sh` at 76a7636f2, Rocq 9.3, with the gororoba-open files
  `trigintaduonion.rs` (sha256 70ae1d7b4c24a25948327025cb1cd0567c6669fb0f0390404b90e0d2cb896ca9) and
  `cariow_factorization.rs` (sha256 fa564a7777a31f10e390de4f757bea0a96125f2e6d5ac054985804b75f4c5657):
  exit 0. The count 488 and three products of 32 coordinates agree; the Rust products with `b*conj(d)` for
  `conj(d)*b` and with `b*c` for `b*conj(c)` are rejected.
- Hosted `quick` workflow: the pull request holds the run of its last head.
- Not run: the full gate `sh ci/check_rocq.sh`; it runs on the push to `main`.
