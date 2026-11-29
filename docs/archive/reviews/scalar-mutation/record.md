# Review of ScalarMutation (pull request 160)

Two local rounds read `lean/GororobaMath/CayleyDickson/ScalarMutation.lean` at 385034e74, with gororoba-quantum pull
request 1057 (the record `docs/evidence/a5-scalar-mutation/`, head cb2387c73) as companion. The first round ran codex
on gpt-daybreak-blue, agy on gemini-4-hydrogen-high and agy on gemini-4-neon-high as red team; the second ran codex on
gpt-daybreak-blue at high effort and agy on gemini-4-neon-medium on one brief for both pull requests. Every reviewer ran
read-only and built nothing. The fixes land in 7b76e6c (each theorem at the generality its proof uses) and 04a9584c
(the isomorphism classification as an iff). `sh ci/check.sh` passes at 04a9584c on the compute workstation: 104
modules warning-free, the axiom audit rejecting its fixture, the kernel replay accepting 104 modules and rejecting
`ReplayFixture.bogus`.

| Reviewer | Finding | Disposition |
|---|---|---|
| codex, agy Hydrogen, agy Neon | `sq_eq_sq_of_mutMul_equiv` assumes `phi 1 = 1` and characteristic zero; the proof needs `2 != 0` and `2 ^ k - 2 != 0` | Fixed in 7b76e6c: `phi 1 = 1` derived, the two nonvanishing hypotheses in place of `CharZero` |
| codex, agy Neon | `mutMul_eq_zero_iff` is stated over a field with `2 != 0` | Fixed in 7b76e6c: every ordered domain, the integers included |
| agy Neon | The trace section is restricted to fields | Fixed in 7b76e6c: every commutative ring |
| codex, agy Hydrogen, agy Neon | `re_zero'` duplicates `Tower.re_zero`; the primed lemma has a library twin | Fixed in 7b76e6c: the library lemmas, and `mul_add_mul_of_re_eq_zero_re` |
| codex | "Hilbert-Schmidt norm" names a squared norm, a trace-form quantity over a general field | Fixed in 7b76e6c: the theorems are named by the Gram trace, with the squared Hilbert-Schmidt norm noted over the reals |
| codex, agy Neon (both rounds) | The classification by `t ^ 2` is stated only as necessity | Fixed in 04a9584c: `Tower.conjEquiv` and `Tower.exists_mutMul_equiv_iff` |
| codex | The pure-kernel theorem could take a domain and a unit parameter | Boundary: the field statement stays, since the inverse of `t` enters `scaleRe`; a domain version is a later generalization |
| codex, agy Hydrogen, agy Neon | Rows A5-684 onward lack `ci/claims/ledger.tsv` coverage | Boundary: `ci/claims/expected-sources.tsv` pins a gororoba-quantum commit, and the rows exist only on pull request 1057; they enter with the pin bump after it merges |
| agy Hydrogen | Conjecture: every unital product with the zero products of the tower is `(ab - c B(u, v)) + a v + b u + t (pure part of uv)` | Refuted by gororoba-quantum A5-690: a definite symmetric nonscalar Q on the antisymmetric part keeps every real zero product of A_5 |
| codex | Conjecture: the zero tensors span the 961-dimensional kernel of `x (x) y -> (xy, yx)`, so scalar mutation is the complete family | Refuted by gororoba-quantum A5-692 and A5-690: the span has dimension 868, bounded by Lemma 9.5 (`Tower.re_halves_eq_zero_of_mk_mul_eq_zero`), B and the cross product, and reached by a rank modulo 32009 |
| agy Neon (first round) | Conjecture: on the pure complement of the doubling unit, the alternating forms that vanish on the zero pairs are the 2 ^ k - 1 cross-product coordinates | Confirmed at level 5 by gororoba-quantum A5-692; other levels open |
| agy Neon (first round) | A family with P of definite symmetric part and a positive form g vanishing on the zero pairs keeps the zero products | Confirmed for symmetric P and g = B (A5-690); the general case stays a hypothesis of the gororoba-quantum record |

## Hosted review

| Reviewer | Finding | Disposition |
|---|---|---|
| Codex (hosted, b498b9d4) | The classification theorems inherit `[Field K]` though their proofs cancel only nonzero scalars | Fixed in 6fe8fac9a: `sq_eq_sq_of_mutMul_equiv`, `conjEquiv` and `exists_mutMul_equiv_iff` over every commutative domain, with an integer instance at level 5; `sh ci/check.sh` passes there |

## Advisor

The Advisor reviewed last, with every finding and its disposition, and confirmed each "Fixed" and "Refuted" row
against the diffs and runs, the iff of 04a9584c and the green `ci/check.sh` there. It set the landing order: this pull
request merges first, and gororoba-quantum cites its merge commit once the `lean` and `rocq` runs of `main` are green
there; the `ci/claims/ledger.tsv` rows for A5-684 to A5-695 follow the merge of gororoba-quantum pull request 1057.

Briefs: [first round](brief-round1.md), [first-round red team](brief-round1-redteam.md),
[second round](brief-round2.md).
