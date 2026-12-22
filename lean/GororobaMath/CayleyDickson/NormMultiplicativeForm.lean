/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.NormMultiplicativeSubspace

/-!
# The pure norm-multiplicative elements of the next level

Convention: `Tower.NormMul a` says that left multiplication by `a` scales the trace form by
`dot a a`, equivalently that `a` is left alternative (`Tower.normMul_iff`). The product of
`Tower R k` is `(a, b) (c, d) = (a c - star d b, d a + b star c)`.

At level `n + 1`, `n ≥ 3`, the pure norm-multiplicative elements are the `(r u, t u + s 1)` with `u`
pure and norm-multiplicative at level `n`. Theorem 3.3 of Moreno, *Alternative elements in the
Cayley-Dickson algebras* (arXiv:math/0404395), treats the elements with two pure halves: such a
pair is alternative exactly when both halves are alternative and linearly dependent. The coordinate
`s` extends it to every pure element. One direction is `Tower.NormMul.exists_eq`. The other holds at
every level and uses the flexible law `(u x) u = u (x u)` alone beside `u (u x) = -dot u u • x`.

## Main results

* `Tower.NormMul.add_smul_one`: adding a real multiple of `1` keeps the norm law.
* `Tower.NormMul.mk_smul_add`: `(r u, t u + s 1)` is norm-multiplicative for every
  norm-multiplicative `u`, pure or not, at every level.
* `Tower.normMul_mk_iff`: the description of the pure norm-multiplicative elements.
-/

public section

namespace CayleyDickson

namespace Tower

/-- Adding a real multiple of `1` keeps the norm law. -/
theorem NormMul.add_smul_one {k : ℕ} {z : Tower ℝ k} (h : NormMul z) (c : ℝ) :
    NormMul (z + c • (1 : Tower ℝ k)) := by
  rw [normMul_iff] at h ⊢
  intro x
  have h' := h x
  rw [star_eq_smul_one_sub z, sub_mul, smul_mul_assoc', one_mul] at h'
  rw [star_add, star_smul', star_one, star_eq_smul_one_sub z]
  simp only [add_mul, sub_mul, mul_add, smul_mul_assoc', mul_smul_comm', one_mul,
    dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_one_right, dot_comm k 1 z,
    re_add, re_smul, re_one]
  have h2 : z * (z * x) = (2 * re k z) • (z * x) - dot k z z • x := by rw [← h', sub_sub_cancel]
  rw [h2]
  module

private theorem NormMul.mk_smul_add_of_pure {k : ℕ} {u : Tower ℝ k} (hu : re k u = 0)
    (h : NormMul u)
    (r t s : ℝ) : NormMul (mk (r • u) (t • u + s • (1 : Tower ℝ k))) := by
  rw [normMul_iff] at h ⊢
  have hs : star u = -u := by
    rw [star_eq_smul_one_sub u, hu, mul_zero, zero_smul, zero_sub]
  have h2 : ∀ x, u * (u * x) = -(dot k u u • x) := fun x => by
    rw [← h x, hs, neg_mul, neg_neg]
  have hr : ∀ d, d * u * u = -(dot k u u • d) := fun d => by
    simpa only [star_mul, star_neg, star_smul', star_star, hs, neg_mul, mul_neg, neg_neg]
      using congrArg star (h2 (star d))
  rintro ⟨c, d⟩
  change star (mk (r • u) (t • u + s • 1)) * (mk (r • u) (t • u + s • 1) * mk c d) = _ • mk c d
  rw [star_mk, mk_mul_mk, mk_mul_mk, dot_mk, smul_mk, mk_inj]
  simp only [star_add, star_sub, star_mul, star_smul', star_star, hs, mul_sub, mul_add, add_mul,
    smul_mul_assoc', mul_smul_comm', one_mul, mul_one, neg_mul, mul_neg, smul_neg,
    neg_neg, h2, hr, real_mul_mul_self_eq, dot_smul_left, dot_smul_right, dot_add_left,
    dot_add_right, dot_one_right, dot_comm k 1 u, re_add, re_smul, re_one, hu]
  constructor <;> module

/-- For norm-multiplicative `u` the element `(r u, t u + s 1)` is norm-multiplicative. -/
theorem NormMul.mk_smul_add {k : ℕ} {u : Tower ℝ k} (h : NormMul u) (r t s : ℝ) :
    NormMul (mk (r • u) (t • u + s • (1 : Tower ℝ k))) := by
  have hv := h.add_smul_one (-re k u)
  have hp : re k (u + (-re k u) • (1 : Tower ℝ k)) = 0 := by
    rw [re_add, re_smul, re_one, mul_one, add_neg_cancel]
  have key : mk (r • u) (t • u + s • (1 : Tower ℝ k)) =
      mk (r • (u + (-re k u) • (1 : Tower ℝ k)))
        (t • (u + (-re k u) • (1 : Tower ℝ k)) + (s + t * re k u) • (1 : Tower ℝ k)) +
        (r * re k u) • (1 : Tower ℝ (k + 1)) := by
    rw [one_eq_mk, smul_mk, mk_add_mk, mk_inj]
    constructor
    · rw [smul_add, add_assoc, smul_smul, ← add_smul]
      simp
    · rw [smul_add, smul_smul, smul_zero]
      module
  rw [key]
  exact (hv.mk_smul_add_of_pure hp r t _).add_smul_one _

/-- At level `n + 1`, `n ≥ 3`, a pure element is norm-multiplicative exactly when it is
`(r u, t u + s 1)` with `u` pure and norm-multiplicative (Moreno, Theorem 3.3, for `s = 0`). -/
theorem normMul_mk_iff {n : ℕ} (hn : 3 ≤ n) {p q : Tower ℝ n} (hp : re n p = 0) :
    NormMul (mk p q) ↔ ∃ u : Tower ℝ n, ∃ r t s : ℝ,
      re n u = 0 ∧ NormMul u ∧ p = r • u ∧ q = t • u + s • (1 : Tower ℝ n) := by
  refine ⟨NormMul.exists_eq hn hp, ?_⟩
  rintro ⟨u, r, t, s, hu, h, rfl, rfl⟩
  exact h.mk_smul_add r t s

end Tower

end CayleyDickson
