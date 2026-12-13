# Doubling and spectral comparison

## Diagonal restrictions

The T3 review covers 3c41b2fe298e41ec22298e8c17f716ff781a5806.
Sonnet high returned a quota error. Muse supplies the independent
review. The acting review checks each finding against the sources.

Review change.diff at 3c41b2fe298e41ec22298e8c17f716ff781a5806 only. Read the file with file tools. Do not execute commands, edit, delegate or use network. Return at most 16 lines giving severity, locator, evidence, falsifier and remedy for each finding and state untested conditions. Check the polarization, order of factors and conjugates, the basis bit indexing, and whether the rank cap and trace bound genuinely double for arbitrary inputs including zero components. Compare Rocq's two restrictions with Lean's matrix identity. The projection implication assumes a uniform lower-level estimate. The sharp majorization, equality classification and a Rocq projection argument remain outside this patch.

| Reader | Finding | Disposition |
|---|---|---|
| Acting review, Muse, Vibe GLM and DeepSeek 1, 3 | The projection step needs symmetric idempotents with trace caps. | GramProjection.towerCompression supplies both projections with these properties. The trace of an idempotent is its rank by projectionRank. The coefficient doubles at a fixed cap. The uniform premise includes zero operands. |
| DeepSeek 2 | The projection proof might require vanishing mixed blocks. | The projection onto the direct sum of coordinate images contains the original range. The nested projection trace inequality controls the full pairing, including the mixed terms. The proof uses only the two diagonal blocks of the larger compression. |
| Muse, Vibe GLM and DeepSeek 4, 5, 6, 8, 9 | Polarization, conjugation order, indexing and parity depend on imported definitions. | Both products give (ax, b star(x)) on the low side and (-star(x)b, xa) on the high side. Polarization uses x, y and x+y. Lean proves the submatrix identities. Rocq checks low and high on all embedded pairs. The projection implication remains Lean-only. |
| Muse, Vibe GLM and DeepSeek 7 | The warning entries need observed diagnostics. | Rocq reports the two inventoried classes at the Stdlib import. The kernel checks both restrictions. |

## Clipped comparison

The next T3 round covers d5afefdac. The Sonnet high quota remains
exhausted. Muse supplies the independent review.

Static review of change.diff at d5afefdac1a1ec8800f995d8e1336f7c7d338a69. Read with file tools only. Do not run commands, edit, use network or delegate. Check the actual real tower theorem for all n+3, rank-capped projection duality, the middle threshold quartet count, scale at zero, model and integral constants, equality and nullity. Try to refute each against its type. The result claims an upper bound, equality iff every positive clipped sum matches, and the forward implication to maximal nullity. It leaves attainment, the reverse implication from nullity and Rocq open. Give severity, locator, evidence, falsifier, remedy and untested conditions within 20 lines.

| Reader | Finding | Disposition |
|---|---|---|
| Acting review | Four unit eigenvalues alone supply only half the slack needed at one. | middle splits on the number strictly above the squared norm. Divisibility by four advances the count from at most 4(n+1) to at least 4(n+2). The compulsory quartet then reaches 4(n+3). |
| DeepSeek and Muse | The brief conflates projection duality with a fixed rank cap. | variational quantifies over all orthogonal projections. In double, each projection supplies its own trace cap to projectionStep. |
| DeepSeek and Muse | The count, index correspondence and imported lemmas require replay. | forced transfers multiplicity via the Euclidean eigenspace. The kernel checks this transfer and the use of divisibility in middle. The scalar scale survives zero because interpolation uses products throughout. |
| Acting review, Muse and DeepSeek | Integrating a pointwise bound yields equality almost everywhere first. Nullity alone does not recover the comparison. | Continuity of the clipped sums composed with the positive part gives equality at every positive threshold. nullity samples below all positive eigenvalues. The implication runs from equality to the kernel dimension. |
| Vibe GLM | The algebraic normalization may fail and divisibility may be redundant. | The build checks every normalization. At n = 0, six twos and four ones give clipped sums 16 and 10 at two and one. Without divisibility they violate the target 12. Projection weights need only lie in the closed unit interval. The reader reports an initial directory listing despite the file-only brief. |

## Attainment

The T3 review covers 7cdcd79f7. Sonnet high again returned a quota
error. Muse supplies the independent review.

Review 7cdcd79f7e0d669fcc859c57ec0ea3cd8d4137d1. Read change.diff only using file tools. Static review only. Do not execute commands, edit, use network or delegate. Try to disprove attainment for the real tower. Check the factor order in spin, signed graph and orthogonality in column, the four-coordinate loss, trace normalization, adjoined-unit indexing, liftWitness and the IsGreatest type. The earlier GramClip.quartic upper bound at n+3 applies to all unit operands. The converse from maximal nullity is outside this change. Return at most 20 lines with severity, locator, evidence, falsifier and remedy for each issue, plus untested conditions.

| Reader | Finding | Disposition |
|---|---|---|
| Acting review | The clipped upper bound alone does not certify a maximum. | exists_witness starts at the quaternion unit embedded in dimension eight and preserves both orthogonality conditions. maximum combines membership and the universal upper bound. |
| Muse | Imported signatures, scalar star, definitional equalities and the order of the two coordinate sums need replay. | The warning-fatal build and kernel check accept the proof. Tower.star_smul' preserves the scalar. halvesSum reindexes both branches and switches their order. |
| DeepSeek | The sign of the quarter turn and the kernel graph depend on the multiplication convention. | AnnihilatorBound.iota_mul_mk_of_star_eq_neg gives (q, -p). The signed graph lemma uses (y, -iy) for y perpendicular to 1, i, a and ia. The column proof consumes each hypothesis. |
| DeepSeek | The skew adjoint, four coordinate losses and trace normalization need justification. | Adjointness and symmetry give dot a (ia) equal to its negative. The proof fixes all four vectors under gramEnd a. Parseval sums their four unit norms. The raw trace of the square scales by the fourth power of the scalar. |
| DeepSeek | The level shift and the base unit need disambiguation. | The docstring specifies the adjoined unit of the quaternion algebra embedded in dimension eight. It is perpendicular to the octonion adjoined unit. The lift goes from n+3 to n+4. GramClip.quartic at n+1 bounds the lifted operand. |
| Vibe GLM 1, 2 | The adjoint calculation was challenged under two alternative definitions of gramEnd. | GramEigenspaceQuaternion.gramEnd_apply gives star a * (a * x). It acts by the squared norm on 1 and a. The proof never moves parentheses by associativity. The suggested quaternion counterexample computes a different map. |
| Vibe GLM 3, 4 | An extra minus sign would change the four-coordinate loss. | Left multiplication by a anticommutes with J. For pure a the Gram map is minus the square of that left multiplication, so two sign changes cancel. The proof derives commutation and checks all four fixed vectors. |
| Vibe GLM 5, 6, 7, 8 | Polynomial normalization, a negated equality and membership in the attainable set require elaboration. | The warning-fatal build and kernel replay accept the squared coefficients, the use of eq_zero_of_neg_eq and the complete IsGreatest term. |

## Replay

Run in lean/ with Lean 4.35.0.

```sh
for name in GramDiagonal GramClip GramExtremum; do
  lake build --wfail GororobaMath.CayleyDickson.$name
  lake env leanchecker GororobaMath.CayleyDickson.$name
done
```

The builds and replays pass. Axiom reports for diagonalBlock,
projectionStep, all_levels, quartic, nullity, maximum, liftWitness
and exists_witness list only propositional extensionality, choice
and quotient soundness.

Run with Rocq 9.3 in a clean directory holding both source files.

```sh
rocq compile CdTowerDomain.v
rocq compile -w all,+default GramDiagonal.v
rocq check -silent -o GramDiagonal
```

The Rocq result covers the two restrictions. The converse from maximal
nullity and the Rocq maximum theorem remain open.
