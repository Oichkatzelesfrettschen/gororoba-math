/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramProjection

/-! # The two diagonal blocks of a doubled Gram matrix -/

@[expose] public section
open CayleyDickson CayleyDickson.Tower Matrix
namespace GramPrefix
variable {n : ℕ}

private theorem rightPair (a x y : Tower ℝ n) :
    dot n (x * a) (y * a) = dot n (a * x) (a * y) := by
  have h := dot_mul_self_comm (x + y) a
  simp only [add_mul, mul_add, dot_add_left, dot_add_right] at h
  linarith only [h, dot_mul_self_comm x a, dot_mul_self_comm y a,
    dot_comm n (x * a) (y * a), dot_comm n (a * x) (a * y)]

private theorem starPair (a x y : Tower ℝ n) :
    dot n (star x * a) (star y * a) = dot n (a * x) (a * y) := by
  have h := dot_star_mul_self (x + y) a
  simp only [star_add, add_mul, dot_add_left, dot_add_right] at h
  rw [← rightPair]
  linarith only [h, dot_star_mul_self x a, dot_star_mul_self y a,
    dot_comm n (star x * a) (star y * a), dot_comm n (x * a) (y * a)]

private theorem entry (a : Tower ℝ n) (i j : BitVec n) :
    gram a i j = dot n (a * e ℝ n i) (a * e ℝ n j) := by
  simp only [Tower.gram, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    mulLeft_apply, basis_apply]
  rw [← dot_eq_sum_repr]

theorem diagonalBlock (a b : Tower ℝ n) (s : Bool) :
    (gram (Tower.mk a b)).submatrix (BitVec.cons s) (BitVec.cons s) = gram a + gram b := by
  ext i j
  rw [submatrix_apply, Matrix.add_apply, entry, entry, entry]
  cases s
  · rw [e_succ_of_not_msb (by simp), e_succ_of_not_msb (by simp)]
    simp only [BitVec.setWidth_cons, mk_mul_mk, star_zero, zero_mul, sub_zero, zero_add, dot_mk]
    rw [← rightPair b (star _) (star _), starPair]
  · rw [e_succ_of_msb (by simp), e_succ_of_msb (by simp)]
    simp only [BitVec.setWidth_cons, mk_mul_mk, star_zero, mul_zero, zero_sub, add_zero,
      dot_mk, dot_neg_left, dot_neg_right, neg_neg]
    rw [starPair, rightPair, add_comm]

/-- A uniform bound on rank-limited projections doubles at the next level.
The squared norms weight the two contributions, including zero operands. -/
theorem projectionStep (r c : ℝ)
    (bound : ∀ (x : Tower ℝ n) (Q : Matrix (BitVec n) (BitVec n) ℝ),
      Qᵀ = Q → Q * Q = Q → Q.trace ≤ r →
      (gram x * Q).trace ≤ c * dot n x x)
    (x : Tower ℝ (n + 1)) (P : Matrix (BitVec (n + 1)) (BitVec (n + 1)) ℝ)
    (hs : Pᵀ = P) (hp : P * P = P) (hr : P.trace ≤ r) :
    (gram x * P).trace ≤ 2 * c * dot (n + 1) x x := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : Tower ℝ n, x = Tower.mk a b := ⟨_, _, rfl⟩
  obtain ⟨U, V, hu, uu, tu, hv, vv, tv, h⟩ := towerCompression (Tower.mk a b) P hs hp
  rw [diagonalBlock, diagonalBlock, Matrix.add_mul, Matrix.add_mul,
    trace_add, trace_add] at h
  rw [dot_mk]
  linarith only [h, bound a U hu uu (tu.trans hr), bound b U hu uu (tu.trans hr),
    bound a V hv vv (tv.trans hr), bound b V hv vv (tv.trans hr)]

end GramPrefix
