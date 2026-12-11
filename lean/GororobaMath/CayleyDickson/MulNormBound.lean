/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DoublingCommutator
public import GororobaMath.CayleyDickson.TraceForm

/-!
# Squared norm of a product at level n: at most 2 ^ (n - 3) times the product of squared norms

Convention: the product of `Tower ℝ n` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(p, q) (c, d) = (p c - star d q, d p + q star c)`, and
`Tower.dot n` is the trace form, the squared Euclidean norm on the basis of `Tower.basis`.

At levels up to 3 the norm is multiplicative (`Tower.dot_mul_mul_left_of_le_three`). One doubling
writes the product as two components, each a difference or sum of two level-`n` products, and the
parallelogram law bounds the squared norm of each component by twice the sum of the two squared
norms. The four products then carry the bound of level `n`, and their squared norms add up to
`(|p| ^ 2 + |q| ^ 2) (|c| ^ 2 + |d| ^ 2)`, so the constant doubles at each level. In terms of the
Gram matrix `M_a = (L_a)ᵀ L_a` of a unit `a`, every eigenvalue lies in `[0, 2 ^ n / 8]`: Corollary
4.8 of Biss, Christensen, Dugger and Isaksen (arXiv 0905.2987).

## Main results

* `Tower.dot_mul_self_le`: `dot (a * y) (a * y) ≤ 2 ^ (n - 3) * (dot a a * dot y y)` for `n ≥ 3`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

/-- The parallelogram bound: `|x ± y| ^ 2 ≤ 2 (|x| ^ 2 + |y| ^ 2)`. -/
theorem dot_sub_self_le {k : ℕ} (x y : Tower ℝ k) :
    dot k (x - y) (x - y) ≤ 2 * (dot k x x + dot k y y) := by
  have h := dot_add_self_add_dot_sub_self x y
  have h0 := dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) k (x + y)
  linarith

theorem dot_add_self_le {k : ℕ} (x y : Tower ℝ k) :
    dot k (x + y) (x + y) ≤ 2 * (dot k x x + dot k y y) := by
  have h := dot_add_self_add_dot_sub_self x y
  have h0 := dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) k (x - y)
  linarith

/-- The squared norm of a product at level `n ≥ 3` is at most `2 ^ (n - 3)` times the product of
the squared norms of its factors. -/
theorem dot_mul_self_le {n : ℕ} (hn : 3 ≤ n) (a y : Tower ℝ n) :
    dot n (a * y) (a * y) ≤ 2 ^ (n - 3) * (dot n a a * dot n y y) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [dot_mul_mul_left_of_le_three le_rfl a y y]
    norm_num
  | succ n hn ih =>
    have hsq : ∀ r : ℝ, 0 ≤ r * r := fun r => mul_self_nonneg r
    obtain ⟨p, q, rfl⟩ : ∃ p q : Tower ℝ n, a = mk p q := ⟨_, _, rfl⟩
    obtain ⟨c, d, rfl⟩ : ∃ c d : Tower ℝ n, y = mk c d := ⟨_, _, rfl⟩
    rw [mk_mul_mk, dot_mk, dot_mk, dot_mk]
    have h1 := dot_sub_self_le (p * c) (star d * q)
    have h2 := dot_add_self_le (d * p) (q * star c)
    have hpc := ih p c
    have hdq := ih (star d) q
    have hdp := ih d p
    have hqc := ih q (star c)
    rw [dot_star_star] at hdq hqc
    have hK : (2 : ℝ) ^ (n + 1 - 3) = 2 * 2 ^ (n - 3) := by
      rw [show n + 1 - 3 = n - 3 + 1 by omega, pow_succ, mul_comm]
    rw [hK]
    nlinarith [dot_self_nonneg hsq n p, dot_self_nonneg hsq n q, dot_self_nonneg hsq n c,
      dot_self_nonneg hsq n d]

end Tower

end CayleyDickson
