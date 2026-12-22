# Review record: findings pin move to gororoba-quantum 6236ed9e8

The findings pin moves from gororoba-quantum 8c127f046 to 6236ed9e8, the merge that names the Lean files of the commutant and
the associative envelope in row A5-762. The source row keeps its claim and its status, so the ledger row keeps its placement
(lean, proved) and `ci/claims/ledger.tsv` is unchanged.

## Checks

- `ci/claims/expected_sources.py --write`, then the check: 1543 listed sources match the commits of gororoba-open and
  gororoba-quantum.
- The commit field changes in all 736 findings rows and the digest in one, line 737 (A5-762); the set of sources is equal.
- `ci/check_claims_ledger.py`: 1543 rows match the library and the Rocq trees.
- No Lean or Rocq source changes, so no proof gate ran.
