# Review record: findings pin move to gororoba-quantum 6236ed9e8

The findings pin moves from gororoba-quantum 8c127f046 to 6236ed9e8, the merge that names the Lean files of the commutant and
the associative envelope in row A5-762. The source row keeps its claim and its status, so the ledger row keeps its placement
(lean, proved) and `ci/claims/ledger.tsv` is unchanged.

## Checks

- `ci/claims/expected_sources.py --write`, then the check: 1543 listed sources match the commits of gororoba-open and
  gororoba-quantum.
- The commit field changes in all 736 findings rows and the digest in one, A5-762 (line 737 of the source file, line 1325
  of the listing); the set of sources is equal.
- `ci/check_claims_ledger.py`: 1543 rows match the library and the Rocq trees.
- No Lean or Rocq source changes, so no proof gate ran.

## Readers

| Reader | Commit read | Findings |
|---|---|---|
| agy, gemini-4-neon-low | 84c837c54 | 0; reran both scripts and the diff of the two source commits |
| opencode, subq-savant-1.4-free (Go), high | 84c837c54 | 2 nits; static reading, source repository unreadable |

1. The line number did not say which file it counts. Fixed.
2. `ci/claims/README.md` lists the earlier pin records and not this one. Fixed.

The owner chose no further reader (2026-12-22 UTC).

The Advisor read the branch after both readers and found no defect in the diff.
