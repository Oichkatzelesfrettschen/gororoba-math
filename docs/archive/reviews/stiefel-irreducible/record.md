# Review record: irreducibility, components, rank and D_14 for Stiefel elements

Change: six Lean modules (`DoublyPureRank`, `KoebisuDoublyPure`, `SplitCoordinates`, `StiefelSpectrumPoint`,
`CofactorIrreducible`, `StiefelComponents`), six root imports, seven claim rows and two changed ones. Tier T3.

## Verdict of the proofs

At `223b839d6`: `lake build --wfail` of the six modules, the root and `AxiomAudit` exits 0; `#audit_axioms` reports 354
declarations with 0 outside the allow list; `ci/replay_modules.lean` passes the six modules; `audit/RepeatedNames.lean`
reports the accepted repetition alone. One changed digit of `pointTable` makes the kernel find three identities of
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
| same | same | `sum_bitVec_cons` and `one_bitVec_ne_zero` repeat existing proofs | `sum_bitVec_cons` fixed in `d55762ee3`, `one_bitVec_ne_zero` with the second reader's findings |
| same | same | `repr_mk_cons_false`, `repr_mk_cons_true` repeat `repr_mk_cons` of `StiefelIndexGroup` | Fixed in `223b839d6`: they are instances of it |
| same | same | `ofVector` wraps `Basis.equivFun`; `cofactorOver ℂ` equals `complexCofactor` | Boundary: `ofVector` is the short name of that inverse with its two evaluation lemmas; other repositories cite the module of `complexCofactor` by digest, so it stays there |
| same | same | Six comments compress or misstate a step | Fixed in `d55762ee3` |
| same | same | Names hide content (`eq_of_coeff_zero`, `false_of_coeff_zero`, `exists_eq_of_map_eq`, `leftPoly`, `rightPoly`, `LevelFour`) | Fixed in `d55762ee3` |
| same | same | Conjecture: for `n >= 6` the factor `g` of `f_n = Q a + z_s² g` is irreducible modulo `Q` and prime to `z_s` there; ten isotropic lines at `n = 6` and nine at `n = 7` modulo 101 support it | Boundary: outside this change; an open question of the Stiefel record in gororoba-quantum |
| opencode, DeepSeek v4.1 flash high | `7b564f6c0` | Its own code agrees: f_6 on lines is irreducible modulo seven primes, D_14 = N abs(Q G)² at a random element, and the ranks at levels 2 to 5 | no change |
| same | same | The module text places `f_5` at level 6, and states the ratio of the constant coefficients ambiguously | Fixed in the commit of this row |
| same | same | `stiefelIdeal` and `newestSet` are described as zero divisors at levels where the statement needs level 4 | Fixed in the commit of this row |
| same | same | `one_bitVec_ne_zero` still repeats `one_index_ne_zero` of `LeftEnvelope` | Fixed in the commit of this row |
| same | same | Two summary lines omit the field and the level bound | Fixed in the commit of this row |
| same | same | The component row: no theorem identifies `twoTermPoint` with `e_s + i e_1`, and none states the correspondence of minimal primes and components | Fixed in the commit of this row for the point (`twoTermPoint_eq`). Boundary for the correspondence: the note names both forms that are proved |
| same | same | The rows of f_6, f_7 and f_8 state a number of variables without a theorem | Fixed in the commit of this row: `card_nonzeroIndex` |
| same | same | Conjecture: the ideal has exactly two minimal primes | Boundary: equivalent to the first reader's conjecture |
| Advisor | `1d3ad4865` | No defect of a statement or proof; this record names an older head and count | Fixed in the commit of this row |
| same | same | The changed digit is not rerun after the table is renamed | rerun at `223b839d6`: the kernel finds the same three identities false |
| same | same | The reason for keeping a copy of `repr_mk_cons` does not hold | Fixed in `223b839d6` |
| same | same | `docs/tower-proof-scope.md` changes; another repository may pin its bytes | confirmed absent: its digest stands in neither gororoba-quantum nor gororoba-open |
| same | same | The component row can state why the closed set is a component | Fixed in the commit of this row |

The agy launcher reports a changed `.git/config`. The change is the branch-tracking entries of another branch of the same
repository; the reviewed worktree is unchanged and the report is complete.

## Not run

`sh ci/check.sh` over the whole library: it runs on the merged commit.
