/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Exterior modes of the Cataldo equation

In logarithmic radius the two columns solve the same scalar equation.
Conjugation removes the exponential carrier. The translated tail starts
at inverse degree two, so two off-diagonal equations feed the first
diagonal exponent correction.
-/

@[expose] public section

namespace GororobaMath.Cataldo

open Real

/-- Pull back a radial solution by r = exp x and divide by the square root of r. -/
theorem radial_pullback (u p : ℝ → ℝ) (x V : ℝ)
    (hu : HasDerivAt u (p (exp x)) (exp x))
    (hp : HasDerivAt p (V * u (exp x)) (exp x)) :
    let v := fun t => exp (-t / 2) * u (exp t)
    let q := fun t => exp (-t / 2) * (exp t * p (exp t) - u (exp t) / 2)
    HasDerivAt v (q x) x ∧ HasDerivAt q ((1 / 4 + exp x ^ 2 * V) * v x) x := by
  have he := Real.hasDerivAt_exp x
  have hw := (((hasDerivAt_id' x).neg).div_const 2).exp
  dsimp only
  constructor
  · convert hw.mul (hu.comp x he) using 1
    · funext t
      simp [Function.comp_def]
    simp only [Pi.neg_apply, Function.comp_apply]
    ring
  · convert hw.mul ((he.mul (hp.comp x he)).sub ((hu.comp x he).div_const 2)) using 1
    · funext t
      simp [Function.comp_def]
    simp only [one_div, Pi.neg_apply, Function.comp_def, Function.comp_apply, Pi.sub_apply,
      Pi.mul_apply]
    ring


/-- Conjugate the logarithmic radial equation by an exponential carrier. -/
theorem carrier (p q : ℝ → ℝ) (x ν V : ℝ)
    (hp : HasDerivAt p (q x) x)
    (hq : HasDerivAt q ((V - ν ^ 2) * p x - 2 * ν * q x) x) :
    HasDerivAt (fun t => exp (ν * t) * p t)
      (exp (ν * x) * (ν * p x + q x)) x ∧
    HasDerivAt (fun t => exp (ν * t) * (ν * p t + q t))
      (V * (exp (ν * x) * p x)) x := by
  have he : HasDerivAt (fun t => exp (ν * t)) (exp (ν * x) * ν) x := by
    simpa using ((hasDerivAt_id' x).const_mul ν).exp
  constructor
  · convert he.mul hp using 1
    ring
  · convert he.mul ((hp.const_mul ν).add hq) using 1
    simp only [Pi.add_apply]
    ring

/-- The Wronskian derivative vanishes for two solutions at the same potential. -/
theorem wronskian_derivative (u v p q : ℝ → ℝ) (x V : ℝ)
    (hu : HasDerivAt u (p x) x) (hv : HasDerivAt v (q x) x)
    (hp : HasDerivAt p (V * u x) x) (hq : HasDerivAt q (V * v x) x) :
    HasDerivAt (fun t => u t * q t - p t * v t) 0 x := by
  convert (hu.mul hq).sub (hp.mul hv) using 1
  ring

/-- Integer distances from the indicial gap bound the off-diagonal inverse. -/
theorem gap (μ : ℝ) (lo : 49 / 10 ≤ 2 * μ) (hi : 2 * μ ≤ 491 / 100)
    (n : ℤ) :
    9 / 100 * |(n : ℝ)| ≤ |((n : ℝ) + μ) ^ 2 - μ ^ 2| := by
  rw [show ((n : ℝ) + μ) ^ 2 - μ ^ 2 = ((n : ℝ) + 2 * μ) * n by ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rcases le_or_gt n (-5) with h | h
  · have h' : (n : ℝ) ≤ -5 := by exact_mod_cast h
    linarith [neg_le_abs ((n : ℝ) + 2 * μ)]
  · have hi' : -4 ≤ n := by omega
    have h' : -4 ≤ (n : ℝ) := by exact_mod_cast hi'
    linarith [le_abs_self ((n : ℝ) + 2 * μ)]

/-- Recover the log coefficient from the three translated coefficient equations. -/
theorem wigner_log (μ a b c h D p q γ : ℝ) (hm : 2 < μ)
    (shift : (4 * μ ^ 2 - 1) * h = 2 * b)
    (tail : D = c - 3 * b * h / 2)
    (left : 4 * (1 - μ) * p = D)
    (right : 4 * (1 + μ) * q = 1)
    (diag : μ * γ = -a * h + p + D * q) :
    γ = -c / (2 * μ * (μ ^ 2 - 1)) - 2 * a * b / (μ * (4 * μ ^ 2 - 1)) +
      3 * b ^ 2 / (2 * μ * (μ ^ 2 - 1) * (4 * μ ^ 2 - 1)) := by
  have h₀ : μ ≠ 0 := by linarith
  have h₁ : μ ^ 2 - 1 ≠ 0 := by nlinarith
  have h₂ : 4 * μ ^ 2 - 1 ≠ 0 := by nlinarith
  have hd : 2 * (μ ^ 2 - 1) * (μ * γ + a * h) = -D := by
    rw [diag]
    linear_combination -(μ + 1) / 2 * left + D * (μ - 1) / 2 * right
  field_simp [h₂]
  have h₃ : μ ^ 2 * 4 - 1 ≠ 0 := by nlinarith
  field_simp [h₃]
  linear_combination (4 * μ ^ 2 - 1) * hd - (4 * μ ^ 2 - 1) * tail +
    (3 * b / 2 - 2 * (μ ^ 2 - 1) * a) * shift

end GororobaMath.Cataldo
