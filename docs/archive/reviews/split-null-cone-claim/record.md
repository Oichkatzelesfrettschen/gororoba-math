# The claims row of C-1805: review record

The branch adds the row of C-1805 (gororoba-open at 2db85464d) to `ci/claims/ledger.tsv` as proved by three Lean theorems, with its pin in
`ci/claims/expected_sources.py`. The rules of `workspace/review_tier.py` read tier T3 (a path under `ci/`). Both readers read
7270f6b22 from one brief with five claims.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | 1 finding; it counted the rows and ran `ci/check_claims_ledger.py` |
| opencode `opencode-go/subq-savant-1.4-free#high` | `workspace/opencode-redteam.sh --visibility public` | 1 finding; its shell was denied, so it checked by reading |

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy, Savant (low) | no planted defect of the calibration reaches the new pin | Fixed: a copy that lists C-1805 at the historical commit has to be rejected |
| 2 | Savant (low, the same finding) | `expected_sources.py` does not see a row missing from both files | Boundary: `ci/check_claims_ledger.py` of the admission gate compares the two source sets, as the reader notes |

Neither reader found a clause of the claim that the three theorems leave out.

Rows 1 and 2 were settled in 9f9418873. The owner was offered further readers on that head and chose none (2026-12-22). The Advisor read it
with these dispositions, upheld both and confirmed that the three theorems state the claim.

## Validation

- `ci/claims/expected_sources.py` with both checkouts: 1,544 sources match; `ci/check_claims_ledger.py`: exit 0.
- `sh ci/check.sh --quick`: exit 0.
