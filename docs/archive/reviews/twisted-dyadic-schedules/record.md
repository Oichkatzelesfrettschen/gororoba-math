# Twisted-dyadic schedules of 108 and 404 multiplications: review record

The branch adds one Rocq module, its registration and a comparison with the Rust schedule it mirrors. The rules of
`workspace/review_tier.py` read tier T3 (paths under `rocq/` and `ci/`). The first two readers read 17120bce7
from one brief that hands them the pull request's text as the claims and the ways to refute it. The further reader read
64bbbc178 from the same brief with the findings and their dispositions.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | no findings |
| opencode `opencode-go/subq-savant-1.4-free#high` | `workspace/opencode-redteam.sh --visibility public` | 4 findings; static read |
| opencode `opencode-go/iceman-contributor-free` (the route has no `high` variant) | same script | no new findings; it repeated rows 1 and 3 and confirmed row 2 |

The further reader follows the owner's standing choice of 2026-12-23: the OpenCode Go free row first, then the
other free rows.

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | Savant, Iceman | the claims ledger has no row for C-1802 and C-1803 | Boundary: the rows need a move of the gororoba-open pin in `ci/claims/expected-sources.tsv`; the pull request carries it as residual risk |
| 2 | Savant | `docs/statements-and-proofs.md` did not list the comparison | Fixed: 675515ccb adds the prover table and the checkout list, and the commit of this record adds the entry beside `ci/compare_split_tower.sh` |
| 3 | Savant, Iceman | `ci/census/header-verdicts.tsv` has no rows for the helper lemmas | Boundary: the census runs on demand over a compiled tree and is no part of the gate; residual risk in the pull request |
| 4 | Savant | the pull-request text called the correction counts 96 and 376 "the counts" | Fixed in the pull-request text |

The last reviewer, the Advisor, read the findings against the source at 64bbbc178. It found row 2 half fixed, the entry in
the prose list of comparisons missing, and asked for the sha256 of the Rust file in place of a commit; both are in the
commit of this record. It raised nothing against the other rows.

## Validation

- `GOROROBA_OPEN=PATH sh ci/compare_twisted_dyadic.sh` at 17120bce7 with the gororoba-open file
  `twisted_dyadic.rs` (sha256 c0796368152ae104a627514b5d5c45611396a02509de0ab71c0c47e2a5b20987):
  28 cases agree, both mutants rejected.
- Hosted `quick` workflow: the pull request holds the run of its last head.
- Not run: the full gate `sh ci/check_rocq.sh`; it runs on the push to `main`.
