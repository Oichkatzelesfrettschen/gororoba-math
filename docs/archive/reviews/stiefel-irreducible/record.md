# Review record: irreducibility, components, rank and D_14 for Stiefel elements

Change: six Lean modules (`DoublyPureRank`, `KoebisuDoublyPure`, `SplitCoordinates`, `StiefelSpectrumPoint`,
`CofactorIrreducible`, `StiefelComponents`), six root imports, seven claim rows and two changed ones. Tier T3.

## Verdict of the proofs

At `d55762ee3`: `lake build --wfail` of the six modules, the root and `AxiomAudit` exits 0; `#audit_axioms` reports 355
declarations with 0 outside the allow list; `ci/replay_modules.lean` passes the six modules; `audit/RepeatedNames.lean`
reports the accepted repetition alone. One changed digit of `leftTable` makes the kernel find three identities of
`StiefelSpectrumPoint` false; the unchanged file compiles.

## Findings

| Reader | Read | Finding | Disposition |
|---|---|---|---|
| agy, Neon high | `87f3bfcac` | Exact computation of f_6 on an integer line (irreducible, factor degrees 3+11 modulo 19 and 1+13 modulo 23), of D_14 from the traces, of the ranks at levels 4 to 6 and of the certificate agrees with every main theorem | no change |
| same | same | The component row names `e_s + i e_1`, and no cited theorem states that point | Fixed in `d55762ee3`: `exists_minimalPrimes_twoTermPoint` and `exists_two_minimalPrimes` state it |
| same | same | `SplitCoordinates` names levels one too low and describes two general embeddings as the cofactor polynomial | Fixed in `d55762ee3` |
| same | same | Two `simp` steps that do not close their goal are not pinned | Fixed in `d55762ee3` |
| same | same | The text claims a reducible zero set, and the theorems state minimal primes | Fixed in `d55762ee3`: `stiefelZeroDivisorSet_eq_union` and `vanishingIdeal_newestSet` state the closed sets |
| same | same | Hypotheses on a square root of -1, characteristic zero and `3 <= k` exceed what the statements need | Fixed in `d55762ee3` |
| same | same | `sum_bitVec_cons` and `one_bitVec_ne_zero` repeat existing proofs | Fixed in `d55762ee3` |
| same | same | `repr_mk_cons_false`, `repr_mk_cons_true` repeat `repr_mk_cons` of `StiefelIndexGroup`; `ofVector` wraps `Basis.equivFun`; `cofactorOver ℂ` equals `complexCofactor` | Boundary: other repositories cite the older modules by digest, so nothing moves out of them, and an import of `StiefelIndexGroup` would tie these modules to its 31 s of kernel tables |
| same | same | Six comments compress or misstate a step | Fixed in `d55762ee3` |
| same | same | Names hide content (`eq_of_coeff_zero`, `false_of_coeff_zero`, `exists_eq_of_map_eq`, `leftPoly`, `rightPoly`, `LevelFour`) | Fixed in `d55762ee3` |
| same | same | Conjecture: for `n >= 6` the factor `g` of `f_n = Q a + z_s² g` is irreducible modulo `Q` and prime to `z_s` there; ten isotropic lines at `n = 6` and nine at `n = 7` modulo 101 support it | Boundary: outside this change; an open question of the Stiefel record in gororoba-quantum |

## Not run

`sh ci/check.sh` over the whole library: it runs on the merged commit.
