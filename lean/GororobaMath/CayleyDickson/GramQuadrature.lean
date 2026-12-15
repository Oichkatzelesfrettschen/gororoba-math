/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith

/-! # Exactness of quadrature with prescribed nodes -/

@[expose] public section
noncomputable section
open Polynomial
namespace GramLimit.Quadrature

/-- Interpolation handles the remainder. Orthogonality handles the quotient. -/
theorem exactness {d k : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ) (z w : Fin d → ℝ)
    (g : ℝ[X]) (hm : g.Monic) (hd : g.natDegree = d) (hp : 0 < d)
    (nodes : ∀ i, g.eval (z i) = 0)
    (base : ∀ f : ℝ[X], f.natDegree < d → L f = ∑ i, w i * f.eval (z i))
    (orth : ∀ f : ℝ[X], f.natDegree ≤ k → L (g*f) = 0)
    (p : ℝ[X]) (deg : p.natDegree ≤ d+k) :
    L p = ∑ i, w i * p.eval (z i) := by
  have hn : g ≠ 1 := by
    intro e
    rw [e, natDegree_one] at hd
    omega
  have hq : (p /ₘ g).natDegree ≤ k := by
    rw [natDegree_divByMonic p hm, hd]
    omega
  have hr := natDegree_modByMonic_lt p hm hn
  rw [hd] at hr
  conv_lhs => rw [← modByMonic_add_div p g, map_add, orth _ hq, add_zero, base _ hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg (eval (z i)) (modByMonic_add_div p g)
  simpa only [eval_add, eval_mul, nodes, zero_mul, add_zero] using
    congrArg (fun x => w i * x) e

/-- One saturated factorial constraint propagates above the support radius. -/
theorem factorial_tail {d : ℕ} (z w : Fin d → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, z i ≤ 23)
    (seed : ∑ i, w i * z i ^ 22 ≤ (Nat.factorial 22 : ℝ)) :
    ∀ n ≥ 22, ∑ i, w i * z i ^ n ≤ (Nat.factorial n : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact seed
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_succ, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (pow_nonneg (hz i) _))
    exact (cap i).trans (by exact_mod_cast (show 23 ≤ n+1 by omega))

end GramLimit.Quadrature
