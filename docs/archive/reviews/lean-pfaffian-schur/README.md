# Pfaffian Schur stack in Lean (pull requests 175, 177, 178, 179): local review

The stack formalizes part U of the Iso -> N- induced-map theorem of gororoba-quantum
(`docs/evidence/a5-exceptional-fibers/working/runs/iso-nm-induced-map/theorem.md`): the unit Schur step, Pfaffian
minor summation and congruence over every commutative ring, the reduction of a Pfaffian of P^T T P modulo m times
the four-Pfaffian ideal, and the class form. The owner chose the reviewers on 2026-12-03: codex daybreak-blue high,
grok and agy Hydrogen high as reviewers; opencode glm and agy Neon medium as red teams, on one brief covering pull
requests 175, 177 and 178 at 1ca0ae28b. After the fixes, the owner chose one agy Neon medium pass on pull request
179 at a7fde2073. No reviewer ran a build; the author's builds and the gate are named below. The Advisor read last.

Reports: [codex](codex.md), [grok](grok.md), [agy Hydrogen high](agy-gemini-4-hydrogen-high.md),
[opencode glm](opencode-glm-5.3.md), [agy Neon medium](agy-gemini-4-neon-medium.md),
[agy Neon medium on pull request 179](agy-gemini-4-neon-medium-pr179.md).

No reviewer found an unsound step, a `sorry`, `native_decide`, a declared axiom, `implemented_by` or a
`set_option` in the four modules. All confirm the row order of the minors (the rows of B, then q increasing) and
that the zero diagonal is necessary over every ring (a counterexample over ZMod 2 without it).

## First round (1ca0ae28b)

| Finding | Reviewer | Disposition |
|---|---|---|
| The reduction took "S alternating" as a hypothesis; nothing proved it for the Schur complement D + X^T B^-1 X, and no theorem stated U2 for the block matrix [[B, X], [-X^T, D]] | all five | fixed in 59d6da60f: `schur_complement_skew`, `schur_complement_diag` (every commutative ring, through `dotProduct_nonsing_inv_mulVec_self`, no division by 2), `transpose_mul_fromBlocks_mul_eq`, `pfaffianAux_mul_fromBlocks_mul_sub_mem`, and the class forms |
| `pfaffianFourIdeal` spans ordered quadruples with repeats; the paper's ideal uses increasing quadruples, and no lemma equated them | codex, Hydrogen, Neon, opencode | fixed in 006ea03dd: `pfaffianFourIdeal_eq_span_sort` for alternating S |
| `IsUnit (pfaffian B)` in one module and `IsUnit B.det` in another, with no conversion | grok, Hydrogen, Neon, opencode | fixed in 4617b0e87: `isUnit_pfaffian_iff_isUnit_det_fin_six`. Boundary: det = Pf^2 is proved in the library at sizes 2, 4 and 6 |
| The constants 6 and 10 sit below the generality of the proof | all five | fixed in 0955ec522: B of size n and lists of length n + 4; the 6 and 10 statements stay as examples |
| `hDs` and `hDd` of the six-block unit law may be droppable | codex, Hydrogen, Neon | boundary (5315bc79b): they are the hypotheses of `schur_pfaffian_six_universal`, which the docstring names |
| The Gram alternating map needed 2 left-regular | Hydrogen | fixed in d417fad3c: `pfaffianAlternatingMapOfAlt` for alternating A over every ring |
| Public one-use helpers, a redundant `DecidableEq`, a `congr 1` resting on a definitional equality of two enumerations | Hydrogen, Neon, opencode | fixed in a7fde2073: helpers private; an entrywise rewrite replaces the `congr 1` |
| The headline calls `pfaffianAux_mul_mul_ofFn` and bypasses the list form `pfaffianAux_mul_mul_eq_sum` | Hydrogen, Neon, opencode | boundary: the list form indexes by attached finsets, and the bridge is longer than the line it would replace |
| The block factorization is the skew case of Mathlib's `Matrix.fromBlocks_eq_of_invertible₁₁` and does not cite it | grok | boundary: the transpose form the congruence needs is not Mathlib's statement |
| `pfaffian_transpose_mul_mul` keeps the zero diagonal where 2 is left-regular | grok | boundary: the every-ring statement needs it; `pfaffianAux_mul_mul_ofFn_of_isLeftRegular` is the form without it |
| Longer Pfaffians lie in m^((length - 4)/2) times the ideal, a sharper statement than m times it | codex, Hydrogen, Neon | recorded: a conjecture, not needed by part U |
| A block B on a 6-subset that is not a prefix of 1..15 needs a shuffle sign depending on q | Neon | boundary: the paper's frame conjugates C(z) into the 6 + 9 prefix form; the instance carries the reindexing |
| Conjectures the lemmas suggest: the unit Schur law at every even size as a collapse of the minor sum at P := E, which would join the cleared-law route of pull request 175 to the summation route; the determinant of an alternating matrix of odd size vanishes over every ring | Neon, opencode, Hydrogen | recorded, not proved here; the two independent routes to the six-block law agree on its sign |
| U3, part L and the 15 x 15 instance are absent | all five | U3: see the second round. Part L and the instance are outside the stack |

## Second round (pull request 179 at a7fde2073)

Neon read the five consensus findings as closed and raised four items.

| Finding | Disposition |
|---|---|
| No composed U3 theorem: `sum_pfaffianSchurCoeff_smul_eq` equates coefficient sums only | fixed in 34d9e061c: `pfaffianFourClass_mul_fromBlocks_mul_congr`, the class of the Pfaffian of P'^T T P' depends on P' only modulo m |
| The docstring of `sum_pfaffianSchurCoeff_smul_eq` claimed class invariance | fixed in 34d9e061c: it states the equality of the two sums |
| Odd n is trivial or vacuous and the docstrings did not say so | fixed in fe7603326. The author corrected the finding for the skew-only factorization lemmas: over ZMod 2 the 1 x 1 matrix 1 is skew with determinant 1, so there a unit determinant forces 2 = 0 |
| The factorization repeated the derivation of `transpose_nonsing_inv_of_skew` | fixed in 24141bd0a |

## Validation (reported by the author, read here)

At fe7603326 on the compute workstation (the commit is the author's statement; the gate log names none, and its closing lines were read for this record): `sh ci/check.sh` exits 0 (118 modules built warning-free, the axiom
audit accepts the library and rejects its fixture, the kernel replay accepts 118 modules and rejects its fixture;
319 s, 16.0 GB peak). `#print axioms` of `Matrix.pfaffianAux_mul_mul_eq_sum`,
`Matrix.pfaffianAux_mul_fromBlocks_mul_sub_mem` and `Matrix.pfaffianFourClass_mul_fromBlocks_mul_congr`:
propext, Classical.choice, Quot.sound. Hosted checks pass (quick, build, rocq-changed, main-gate) at fe7603326 and at the heads of pull requests 175 (6e4da81e0), 177 (f149a3edd) and 178 (1ca0ae28b).
Read from source at fe7603326 for this record: the statement of `pfaffianFourClass_mul_fromBlocks_mul_congr`, the
reworded docstring, the odd-n sentences, and a text search of the four modules for `sorry`, `native_decide`,
`axiom`, `implemented_by` and `set_option` (none).

The stack proves the residue-class formula. It does not prove that the matrix is the map the two slices induce:
part L and the instance remain.
