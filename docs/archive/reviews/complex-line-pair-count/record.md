# Review record: index pairs that meet the complex line

Tier T3. The brief is `brief.md` beside this record.

## Readers, head `3df3f340a`

| Reader | Verdict | Findings |
| --- | --- | --- |
| agy, Neon high | not run: the account's usage read 0 percent for every model group | - |
| agy, another model (first fallback route) | not run: the same quota | - |
| opencode, `deepseek-v4.1-flash` high (second reader, the T3 order) | revise | 1 |

| # | Finding | Disposition |
| --- | --- | --- |
| 1 | Row C-1796 reads `proved` and names no declaration for the total of 8,128 pairs. | Fixed in `3ac866eee`: the row and the README name `CayleyDickson.card_indexPairs_128`. |

The reader checked the statement by hand at `D = 4`, `m = 2`, the arithmetic `8128 - 7875 = 253`, the module rules
and the three names against existing declarations, with no further finding.

## Later pass, head `711c083de`

| Reader | Verdict | Findings |
| --- | --- | --- |
| opencode, `iceman-contributor-free` (free order, the vacant first seat) | accept | 0 |

The brief added the clause map of the pinned statement and asked whether the two-term clause needs its own
declaration. The reader found no rule of `ci/claims/README.md` that requires one declaration per clause and no gap
between "unordered index pair" and the two-element subsets counted.

## Advisor, last reader

The Advisor read head `dfe979399` with the disposition above.

| # | Ruling | Disposition |
| --- | --- | --- |
| A1 | The complement count is valid and 8,128 - 7,875 = 253; the fix of finding 1 is right. | No change. |
| A2 | Read the pinned statement in full and map every clause to a declaration. | Fixed in `711c083de`: the note states that the two-term clause is the contrapositive of the first declaration. |
| A3 | One report for two seats. | Fixed: the later pass above. |
| A4 | The build verdict covered files sent to the build machine, not a commit. | Fixed: the sha256 of both Lean files there equals the committed files. |
| A5 | The quick gate ran before the module was tracked. | Boundary: the hosted `quick` run on the pull request's head is the cited run. |

## Validation

On Lean 4.38.0-rc2, head `b5d5ffe0d` (the Lean lines are unchanged since): `lake build --wfail` of the module and of
`GororobaMath`, the scoped axiom audit (9 declarations, 0 outside the allow list), the kernel replay of the module
and `sh ci/check.sh --quick` each exit 0. `python3 ci/check_claims_ledger.py` exits 0 on the head that files this
record.
