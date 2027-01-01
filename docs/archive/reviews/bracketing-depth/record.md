# Review record: the depth law and the range of the Jordan triple identity

Pull request 481. Tier T3 (paths under `lean/`). Files: `BracketingDepth.lean`, `JordanTripleOrder.lean` and `JordanTripleIdentity.lean` of
`lean/GororobaMath/CayleyDickson/`. `agy` on gemini-4-neon-high read 1cb834732.

## Findings of the first reader

| Finding | Verdict | Action |
|---|---|---|
| The direction from alternative to the triple identity needs no order and no cancellation | survives | `Tower.jordanTripleOn_of_isAlternative` over every commutative ring with the identity as star, by adjoining the unit (`Tower.adjoinOne`) |
| The converse needs no nontrivial ring | survives | `NoZeroDivisors` in place of `IsDomain` |
| `lift_e_eq` leaves the sign open when `2 = 0`, and no theorem recovers it otherwise | survives | the docstring says so; `Tower.freeMagmaLift_e_eq_iff` |
| No theorem says that two bracketings of the same leaves have one index | survives | `Tower.bracketIndex_eq_of_perm` |
| The range of the counterexample is stated in one direction | survives | `Tower.isAlternative_nullSubalgebra_iff`: alternative exactly when `4 = 0` |
| The `first` block there can close by `linear_combination h.2.2.2` | refuted: the sign is negative, and the build fails with the proposed term | `linear_combination -h.2.2.2` |
| `one_mem_of_ne_zero` repeats the proof of `dot_smul_one_mem` | survives | it now uses that lemma |
| `choose_two_add` is a case of the identity of Vandermonde in Mathlib | survives | private |
| `lift_e_eq` clashes with the level embedding `Tower.lift`; `nullPlane` has rank 4; `nullVec_sub` stands apart | survives | `freeMagmaLift_e_eq`, `nullSubalgebra`, moved |
| `associator_add_associator_swap` should read `_rev` | boundary: the name is on `main` since pull request 439 | none |
| `bracketSign_xor_cons` uses less than equal leaves: equal multiplicities mod 4 suffice | survives, as both readers say | `Tower.bracketSign_xor_cons_of_choose_two` asks for one parity of `w.choose 2`; the version for equal leaves follows from it |
| The iterated law over several doublings is not stated | boundary: `Generic.cons` carries the hypothesis to the next level, and the docstring now says so | none |
| A subalgebra of rank 3, `a = b`, is a smaller counterexample | survives as the reader's computation, not formalized | recorded here |

The reader compared `bracketSign_cons` with the doubling product on 1,804 generic cases, 144 of them with repeated leaves, the level
theorem over rings in which 2 is a zero divisor, and the counterexample over `ZMod 5` and the Gaussian integers, without a
difference.

## Findings of the second reader

opencode on deepseek-v4.1-flash read a6d678d77.

| Finding | Verdict | Action |
|---|---|---|
| `bracketSign_xor_cons` asks for more than its proof uses | survives | see above |
| `bracketSign_xor_cons_of_depth_parity` also holds for one `b` when the two depth sums agree | boundary: that case is `bracketSign_xor_cons` read at this `b`; the theorem is the statement for every `b` at once | none |
| The list of main results promises the sign also when `2 = 0` | survives | reworded |
| The private `choose_two_add` still restates a case of a Mathlib identity | boundary: a private step of one proof; the general identity is a sum over an antidiagonal that needs more steps to reduce | none |
| The docstring of the equivalence speaks of a nonzero multiple of the unit without a theorem | boundary: `dot_smul_one_mem` with `dot_self_ne_zero` | none |
| No theorem composes several doublings, and the counterexample is stated at level 4 alone | boundary: later work | none |

The reader found no discrepancy in `bracketSign_cons` at levels 1 to 3, in the level theorem over `ZMod 8`, or in the product formula over
`ZMod 5`, `ZMod 13`, `ZMod 25` and the Gaussian integers. It confirmed the negative sign of the `linear_combination`.

The Advisor read both reports with their dispositions. Two further readers of tier T3, vibe and andorra, were not started here: on the same day
both ended without a report on another change of this size.

## Verification

On Linux x86-64 with Lean 4.38.0-rc2 and Mathlib v4.38.0-rc2, in a clean checkout of 4c8b38664; the commits after it change this record alone.

- `sh ci/check.sh --build`: exit 0 in under 18 minutes. Build of 19885 jobs without a warning, the axiom audit of 30456 declarations with 0 outside the allow list, the repeated
  names, the import rules and the lints.
- `sh ci/check.sh --quick=records`: passed.
- `ci/replay_modules.lean` on the three modules: PASS.
- The kernel replay of every module, the last step of the full gate: not run.
- Hosted checks: not run. GitHub starts no job for the account since 2026-12-31 (billing lock); the owner admits a merge on the hosted Codex round
  until it is cleared.

An earlier build of the same day reported success without `BracketingDepth`, because the build host held an old root file. The checkout by commit
was adopted for that reason.

## Prior work

O. Loos, Alternative Tripelsysteme, Math. Ann. 198 (1972), 205-238 (DOI 10.1007/BF01431153), section 1.2(b) p. 206 and section 1.6 p. 208,
has the direction from alternative to the Jordan triple identity, and Proposition 5.1(b) p. 226 a partial converse. The text makes no
statement that the identity forces a subalgebra to be alternative. No novelty is claimed.
