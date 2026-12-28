# Findings pin at gororoba-quantum 84155ade4

`QUANTUM_FINDINGS` of `ci/claims/expected_sources.py` moves from 456715505 to 84155ade4. A cell-by-cell comparison of
`docs/evidence/a5-exceptional-fibers/ledger.tsv` at the two commits finds the same 744 ids in the same order, and changes
in four columns alone:

| Column | Rows | Rows changed |
|---|---|---|
| primes | 71 | rows that read `any` and rest on real operands or on named primes; they read `char0` (53), `both` (11) or `32009` (7) |
| basis | 8 | A5-225, A5-227, A5-378, A5-661, A5-723, A5-757, A5-765, A5-767 |
| updated | 2 | A5-378, A5-723 |
| evidence | 1 | A5-757, which cites `lean/GororobaMath/CayleyDickson/NewestLiftStationary.lean` |

No claim, status or falsifier changes, so no placement changes. The digests of `ci/claims/expected-sources.tsv` cover whole
lines and are written again by `ci/claims/expected_sources.py --write`; the check then matches 1,552 sources.
