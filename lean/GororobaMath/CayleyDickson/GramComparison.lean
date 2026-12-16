/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFrequency
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A polynomial improvement in the reflected octonion tail

The comparison is between two explicit functions. Its use for a tower
law requires the spectral and Gaussian identifications separately.
-/

@[expose] public section
noncomputable section
open Real Set
namespace GramLimit.Comparison

def octonion (x : ℝ) : ℝ :=
  let y := 4*x
  (exp (-(2*y)) * (2 + Frequency.e5 (2*y) + (2*y)^6/720) +
   exp (-y) * (2*y + y^3/3 + y^5/60)) / 8

def gain (y : ℝ) : ℝ := 1 + y^3/3 + 5*y^4/12 + 4*y^5/15 + 4*y^6/45

private theorem lift_sign (f g : ℝ → ℝ) (hz : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      exact hg x (interior_subset hx)
  intro x hx
  exact hz.ge.trans (hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx)

private def r₀ (y : ℝ) :=
  exp y * (y^5/60 + y^3/3 - y^2 - 2) + y^4/4 + y^3 + 2*y^2 + 2*y + 2
private def r₁ (y : ℝ) :=
  exp y * (y^5/60 + y^4/12 + y^3/3 - 2*y - 2) + y^3 + 3*y^2 + 4*y + 2
private def r₂ (y : ℝ) :=
  exp y * (y^5/60 + y^4/6 + 2*y^3/3 + y^2 - 2*y - 4) + 3*y^2 + 6*y + 4
private def r₃ (y : ℝ) :=
  exp y * (y^5/60 + y^4/4 + 4*y^3/3 + 3*y^2 - 6) + 6*y + 6
private def r₄ (y : ℝ) :=
  exp y * (y^5/60 + y^4/3 + 7*y^3/3 + 7*y^2 + 6*y - 6) + 6
private def r₅ (y : ℝ) :=
  exp y * (y^5/60 + 5*y^4/12 + 11*y^3/3 + 14*y^2 + 20*y)

private theorem remainder : ∀ y, 0 ≤ y → 0 ≤ r₀ y := by
  refine lift_sign r₀ r₁ (by norm_num [r₀]) ?_ (lift_sign r₁ r₂ (by norm_num [r₁]) ?_
    (lift_sign r₂ r₃ (by norm_num [r₂]) ?_ (lift_sign r₃ r₄ (by norm_num [r₃]) ?_
    (lift_sign r₄ r₅ (by norm_num [r₄]) ?_ (by intro y hy; unfold r₅; positivity)))))
  all_goals delta r₀ r₁ r₂ r₃ r₄ r₅
  all_goals
    intro y
    apply HasDerivAt.congr_deriv
    · repeat' first
        | exact Real.hasDerivAt_exp _
        | exact hasDerivAt_id' _
        | exact hasDerivAt_const _ _
        | apply HasDerivAt.fun_sub
        | apply HasDerivAt.fun_add
        | apply HasDerivAt.fun_pow
        | apply HasDerivAt.div_const
        | apply HasDerivAt.fun_mul
    · norm_num
      ring

/-- At cutoff zero the polynomial equals one and the additive term equals one eighth. -/
theorem compare (x : ℝ) (hx : 0 ≤ x) :
    Reflection.lower x + exp (-8*x) * gain (4*x) / 8 ≤ octonion x := by
  have hr := mul_nonneg (exp_pos (-8*x)).le (remainder (4*x) (by positivity))
  have he : exp (-8*x) * exp (4*x) = exp (-4*x) := by
    rw [← exp_add]; congr 1; ring
  unfold r₀ at hr
  unfold Reflection.lower octonion gain Frequency.e5
  dsimp only
  rw [show -(2*(4*x)) = -8*x by ring, show -(4*x) = -4*x by ring]
  rw [← he]
  linarith only [hr]

theorem strict_gain (x : ℝ) (hx : 0 < x) :
    Reflection.lower x + exp (-8*x) / 8 < octonion x := by
  refine lt_of_lt_of_le ?_ (compare x hx.le)
  have h : 1 < gain (4*x) := by
    unfold gain
    have hp : 0 < (4*x)^3/3 + 5*(4*x)^4/12 + 4*(4*x)^5/15 + 4*(4*x)^6/45 := by positivity
    linarith
  exact add_lt_add_right (div_lt_div_of_pos_right
    (lt_mul_of_one_lt_right (exp_pos _) h) (by norm_num)) _

theorem at_zero : octonion 0 = Reflection.lower 0 + 1/8 := by
  norm_num [octonion, Reflection.lower, Frequency.e5]

end GramLimit.Comparison
