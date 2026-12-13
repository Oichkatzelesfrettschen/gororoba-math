# Coordinate compression of the doubled Gram operator

The T3 review covers 37a42f904eba4c989b5ddfc1e22d5fcaa7dbb780.
The acting review reconciles the static reports. The Sonnet high
replacement for Neon returned HTTP 429 before review. Muse supplies
the independent review and Vibe GLM checks the projection argument.

## Brief

Read only change.diff at 37a42f904eba4c989b5ddfc1e22d5fcaa7dbb780. Static read only. Do not execute commands, delegate, edit or use network. Give severity, locator, evidence, falsifier and repair per finding in under 22 lines. State untested conditions. Test each theorem against its type. Check the coordinate images, rank control for an idempotent, symmetry and nested projection use, index equivalence, real tower Gram reindexing, trace normalization and both Ky Fan selection hypotheses. The construction for the actual doubled Gram takes both cutoffs and cardinality caps as inputs. Lower-level operand splitting, equality and extremizer classification remain open.

## Findings

| Reader | Finding | Disposition |
|---|---|---|
| Acting review | Projecting onto a coordinate image can lose rank. | The proof uses finrank_map_le on each image separately. The range of an idempotent determines its trace. Symmetry enters the compression inequality. |
| Muse and Vibe GLM F1, F2, F5 | The block action, projection fields and coordinate coercions depend on the matrix and Euclidean APIs. | The pinned Lean build checks the range witnesses, the action on both components and the cover identity. |
| Muse and Vibe GLM F3, F4 | The Gram reindexing and the final block identification need definitional equalities. | Tower.gram is the transpose product in the stated basis. Reindexing both factors uses submatrix_mul_equiv. The kernel accepts the block identification. |
| Vibe GLM F6, F7 | The static reading leaves imported signatures and tactic elaboration untested. | The build and kernel replay check the imported signatures and proof terms. |
| Muse and acting review | Each spectral cutoff needs ordering, nonnegativity and a cardinality bound. | towerKyFan takes both selections as hypotheses. It permits ties at each threshold. |
| DeepSeek | The two submatrix arities and the coercion from Euclidean vectors may prevent elaboration. | IsHermitian.submatrix uses one index map. Matrix.submatrix uses two. The checked proof accepts the coordinate coercions and the transpose product. The reader attempted a shell call that the tool rejected. |
| DeepSeek | The cardinality hypothesis excludes ranks above half the ambient dimension. | This limits towerKyFan as stated. The unrestricted towerCompression still applies. The proof uses nested projections in compressBlocks, which controls cross terms without identifying U with the corresponding block of P. |

## Replay

Run in lean/ with Lean 4.35.0.

```sh
lake build --wfail GororobaMath.CayleyDickson.GramProjection
lake env leanchecker GororobaMath.CayleyDickson.GramProjection
```

The axiom reports for GramPrefix.coordinateCover, GramPrefix.towerCompression
and GramPrefix.towerKyFan list only propositional extensionality, choice
and quotient soundness. The reviewed head leaves splitting the operands,
equality and extremizer classification open.
