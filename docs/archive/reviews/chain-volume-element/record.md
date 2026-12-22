# Review record: volume element of the eleven-unit chain of Tower 7

Pull request 383 (`lean/chain-volume-element`), tier T3 (proof paths). `agy` on gemini-4-neon-low read ba45f1f5a and 4a7910475; opencode on subq-savant-1.4-free read 4a7910475. The owner chose no further reader. The Advisor read 0efcf1ba2 last.

## Verification

On the compute workstation, Lean 4.35.0, at 0efcf1ba2:

- `lake build --wfail AxiomAudit GororobaMath.CayleyDickson.ChainVolumeElement`: exit 0.
- `#audit_axioms` on the module: 26 declarations, 0 outside the allow list.
- `lake env leanchecker GororobaMath.CayleyDickson.ChainVolumeElement`: exit 0.
- `ci/compare_chain_volume.sh` against gororoba-quantum ec016efc5: 128 indices agree, and the reference with one negated column is rejected.
- A copy with one changed bit of `chainSign` fails in all three `decide +kernel` tables.

## Dispositions

| # | Finding | Readers | Disposition |
|---|---|---|---|
| 1 | The `decide +kernel` docstrings state no measured cost | agy | fixed in 4a7910475 |
| 2 | `chainAct_index_ne` evaluates a table that `chainAct_index` makes redundant | agy | fixed in 4a7910475: it follows from `120 ≠ 0` |
| 3 | The commutation table takes about 30 s of kernel checking | acting session | fixed in 4a7910475: one bound sign mask lowers the module from about 35 s to about 3 s |
| 4 | "The last two results" credits the zero diagonal to the Clifford sign rule | agy, Savant | fixed in 0efcf1ba2: the header names `chainOmega_chainOmega_e` and `e_mul_chainOmega_e` |
| 5 | The mirrored-definition rule owes a comparison with `chain_volume_element` of gororoba-quantum | agy, Savant | fixed in 0efcf1ba2: `ci/compare_chain_volume.sh` and the docstring of `chainAct` |
| 6 | The header credits the index `x ^^^ 120` to `chainOmega_e` | Savant | fixed in 0efcf1ba2: `chainAct_index` has its own bullet |
| 7 | The module records no mutation of the bound mask | Savant | fixed: this record and the message of 4a7910475 hold it |
| 8 | The size of `chainAct_eq` omits the 128 index comparisons | Savant | boundary: the docstring states the exclusive or as part of the goal and counts the sign steps, which carry the cost |
| 9 | A table-free proof: eleven pairwise anticommuting operators of square `-1` give both identities on every vector | agy | survives as new work: it needs the pairwise anticommutation of the left multiplications on the whole tower, which no theorem of the library states |
| 10 | No table-free proof exists, since the tower is not associative | Savant | refuted: composition of linear maps is associative, so finding 9 needs no associativity of the tower |

Hosted Codex, one round on a5878f2fa: clean comment at 2026-12-22T01:14:21Z. The merge with main eef190f10 resolves one conflict in `docs/statements-and-proofs.md`, where both sides extend the same two lists.

Findings: 10. Fixed 7, boundary 1, new work 1, refuted 1.
