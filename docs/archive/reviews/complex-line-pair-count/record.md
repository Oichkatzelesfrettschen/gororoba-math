# Review record: index pairs that meet the complex line

Tier T3. The brief is `brief.md` beside this record.

## Readers, head `3df3f340a`

| Reader | Verdict | Findings |
| --- | --- | --- |
| agy, Neon high | not run: the account's usage read 0 percent for every model group | - |
| opencode, `deepseek-v4.1-flash` high (the T3 order, filling the vacant seat) | revise | 1 |

| # | Finding | Disposition |
| --- | --- | --- |
| 1 | Row C-1796 reads `proved` and names no declaration for the total of 8,128 pairs. | Fixed in `3ac866eee`: the row and the README name `CayleyDickson.card_indexPairs_128`. |

The reader checked the statement by hand at `D = 4`, `m = 2`, the arithmetic `8128 - 7875 = 253`, the module rules
and the three names against existing declarations, with no further finding.

## Validation

On Lean 4.38.0-rc2, head `b5d5ffe0d` (the Lean lines are unchanged since): `lake build --wfail` of the module and of
`GororobaMath`, the scoped axiom audit (9 declarations, 0 outside the allow list), the kernel replay of the module
and `sh ci/check.sh --quick` each exit 0. `python3 ci/check_claims_ledger.py` exits 0 on the head that files this
record.
