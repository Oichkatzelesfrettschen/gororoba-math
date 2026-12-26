# Review record: the 128D pair count

| Reader | Head | Verdict |
|---|---|---|
| agy, tier T3 | bd5d3c8f1 | accept |
| Advisor | bd5d3c8f1 | accept, on the condition that the second reader adds nothing substantive |

| Finding | Reader | Disposition |
|---|---|---|
| The comment on `singular_pairs_spec` names fewer levels than the theorem covers | agy | fixed: every level |
| The ledger's proof list leaves out `In_index_pairs`, which ties the counted list to the pairs of the claim | agy, Advisor | fixed: added; `operand_nonzero` follows from `scaled_operand_nonzero` at scale 1 |
| `integer_signed_zero_divisors` evaluates the two lists again | agy | no change: about 9 s of kernel time |
