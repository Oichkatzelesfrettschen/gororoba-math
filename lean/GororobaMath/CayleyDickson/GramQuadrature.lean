/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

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
    (orth : ∀ f : ℝ[X], f.natDegree ≤ k → L (g * f) = 0)
    (p : ℝ[X]) (deg : p.natDegree ≤ d + k) :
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
    exact (cap i).trans (by exact_mod_cast (show 23 ≤ n + 1 by omega))

/-- The low nodes cost at most the seventh moment times a power of four.
The high node pays from the order - 22 budget at its smallest allowed radius. -/
theorem middle (n : ℕ) (hn : 8 ≤ n) (hu : n < 22) :
    (4 : ℝ) ^ (n - 7) * (5019681961 / 9035415) +
      Nat.factorial 22 / (22559 / 1000 : ℝ) ^ (22 - n) < Nat.factorial n := by
  interval_cases n <;> norm_num [Nat.factorial]

theorem split_budget (n : ℕ) (hn : 8 ≤ n) (hu : n < 22)
    (low high : ℝ) (hl : low ≤ 4 ^ (n - 7) * (5019681961 / 9035415))
    (hh : high * (22559 / 1000) ^ (22 - n) ≤ Nat.factorial 22) :
    low + high < Nat.factorial n :=
  lt_of_le_of_lt (add_le_add hl ((le_div_iff₀ (by positivity)).mpr hh)) (middle n hn hu)

end GramLimit.Quadrature
