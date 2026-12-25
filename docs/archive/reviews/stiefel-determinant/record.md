# Review record: determinant, nullity, dimension and index-group theorems for Stiefel elements

Change: seven Lean modules (`PfaffianSquare`, `DoublyPureDeterminant`, `SignPattern`, `StiefelIndexGroup`,
`PolynomialZeroSetDimension`, `StiefelZeroDivisorDimension`, and one `simp` step of `StiefelSupport`), six root
imports and five rows of `ci/claims/ledger.tsv`. Tier T3.

## Verdict of the proofs

At `c8b6a79c5`: `lake build --wfail` of the seven modules, the root and `AxiomAudit` exits 0; `#audit_axioms` reports
356 declarations with 0 outside the allow list; `ci/replay_modules.lean` passes the seven modules;
`audit/RepeatedNames.lean` reports the accepted repetition alone. Later commits change two module texts and this
record, and no declaration.

## Findings

| Reader | Read | Finding | Disposition |
|---|---|---|---|
| agy, Neon high | `23f0db7f2` | Exact determinants and ranks at levels 3 to 6 agree with every main theorem | no change |
| same | same | Module texts omit the bounds `n >= 3`, `m >= 2`, `m >= 3`, `n >= 4` and the nonzero hypotheses | Fixed in `c8b6a79c5` |
| same | same | `SignPattern` states a classification of the 128 patterns that no theorem proves | Fixed in `c8b6a79c5`: marked as neither proved nor used |
| same | same | `StiefelIndexGroup` names the support of `y` where the theorem bounds the coordinates of the halves | Fixed in `c8b6a79c5` |
| same | same | The determinant row claims a degree that a zero polynomial also satisfies | Fixed in `c8b6a79c5`: `cofactorPolynomial_ne_zero`, `totalDegree_cofactorPolynomial` |
| same | same | The dimension theorem states neither the cone property nor that unit pairs exist | Fixed in `c8b6a79c5`: `smul_mem_stiefelZeroDivisorSet`, `exists_mem_stiefelZeroDivisorSet_sqNorm` |
| same | same | Hypotheses that could be dropped: `y != 0`, the newest index in `H`, `3 <= k` for the Stiefel cone, and four in helper lemmas | Boundary: the statements match the written theorems |
| same | same | `PureConeDim d` names the dimension on the sphere, not of the cone | Boundary: its text states both dimensions |
| same | same | The dimension is Hausdorff dimension; algebraic components, measure and two-sided zero divisors are not stated | Boundary: the ledger note and the module text say so |
| same | same | Conjecture: for `n >= 6`, `f_n = z_s^2 B_n` modulo `Q` with `B_n` irreducible there, so the zero divisors have two components | Boundary: outside this change; its reader tested `n = 6` in full and `n = 7` in part, modulo a prime |
| opencode, DeepSeek v4.1 flash high | `c8b6a79c5` | Confirms each disposition above; exact checks modulo a prime at levels 5 and 6 agree | no change |
| same | same | "The eight representatives" suggests an exact class count, and the theorem states only that every pattern reaches one of them | Fixed in the commit of this record |
| same | same | The header formula for the Pfaffian omits the condition `z 0 = 0` | Fixed in the commit of this record |
| same | same | The row on index groups says "support S" where the theorem bounds the halves | Refuted: the source defines `S` as the indices `k` with `z_k != 0`, `z = p + i q` |
| same | same | Conjecture: the restriction of `f` to an index group of order 16 is not identically zero | Boundary: outside this change |

| Advisor | `54e7d5306` | The row A5-364 reads `proved` while its ledger statement is cut at 30 words | confirmed on the full source row: its clauses are the zero divisor, `N^4 \|Q G\|^4`, and `\|Pf A(z, conj z)\|^4`, the last by `borderedPfaffian_eq` at `w = conj z`, now cited |
| same | same | The pull-request text names an earlier head and no tier | Fixed in the pull-request text |
| same | same | The two conjectures need a durable home | the open questions of the Stiefel record in gororoba-quantum, `docs/evidence/stiefel-pfaffian-higher/README.md` |

The agy launcher ended with exit 5 because `.git/config` changed during the run. The change is the branch-tracking
entries of another branch of the same repository; the reviewed worktree is unchanged and the report is complete.

## Not run

`sh ci/check.sh` over the whole library: the nightly and on-demand workflow holds it.
