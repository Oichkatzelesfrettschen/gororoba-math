# Findings pin at gororoba-quantum 462401067

`QUANTUM_FINDINGS` of `ci/claims/expected_sources.py` moves from 84155ade4 to 462401067, the merge of gororoba-quantum
pull request 1380. A cell-by-cell comparison of `docs/evidence/a5-exceptional-fibers/ledger.tsv` at the two commits finds
the same 744 ids in the same order, and changes in one column alone:

| Column | Rows | Rows changed |
|---|---|---|
| basis | 9 | A5-262, A5-629, A5-662, A5-757, A5-763, A5-764, A5-765, A5-767, A5-770 |

Each new text cites Lean files of this repository at ac1345cd6 by path and SHA-256, or narrows a boundary sentence to
what `lean/GororobaMath/CayleyDickson/PythonSign.lean` proves. No claim, status or falsifier changes, so no placement
changes.

The notes of the nine rows in `ci/claims/ledger.tsv` were read against the new texts, and every note was searched for the
finite comparison of `ci/compare_signs.sh`. Two notes, A5-757 and A5-762, named that comparison at levels 3 to 6 as the link
between the Lean sign and `cd_core.cd_sign`; they now name `PythonSign.cdSign_eq_sign`, which holds at
every level k on indices below 2^k. The
open parts that the notes of A5-262, A5-629, A5-763, A5-764 and A5-770 list have no theorem at ac1345cd6, so those rows
stay `partial`.

The digests of `ci/claims/expected-sources.tsv` cover whole lines and are written again by
`ci/claims/expected_sources.py --write`; nine digests change, and the check then matches 1,552 sources.

## Local readers

| Reader | Result | Disposition |
|---|---|---|
| agy Neon low | no finding on four claims | none needed |
| subq-savant-1.4 | the two notes said "at every level" without the index bound of `cdSign_eq_sign`; at k = 2 and q = 4 the two signs differ | both notes and this record name indices below 2^k |
