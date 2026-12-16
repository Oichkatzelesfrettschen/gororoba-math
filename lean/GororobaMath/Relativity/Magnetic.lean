/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.Screened

/-!
# Magnetic charge and a cold two-ended geometry

The field equations assume an open-line conformal state plus a radial
Maxwell field. The angular index and the state choice are physical inputs.
-/

@[expose] public section
namespace Relativity.Magnetic
open Filter Topology
noncomputable section

/-- In rationalized units, n is the flux magnitude and f the species count.
The dimensionless electromagnetic coupling is alpha. -/
theorem chargeScale (G n f alpha : ℝ) (g : 0 < G) (index : 0 < n)
    (coupling : 0 < alpha) (weak : alpha * f < 6 * Real.pi * n) :
    G * n * f / (12 * Real.pi) < 2 * (G * n ^ 2 / (4 * alpha)) := by
  field_simp
  nlinarith

/-- Combining the angular, null and radial equations removes the
velocity derivative without dividing by the critical coefficient. -/
theorem eliminate (r v h b K a Q : ℝ)
    (angular : r ^ 2 * K + r * (b + h * v) = Q)
    (nullEq : r * (b - h * v) + a * (K - h ^ 2) = 0)
    (radial : v ^ 2 - 1 + 2 * r * v * h + Q + a * h ^ 2 = 0) :
    (r ^ 2 - a) * K = v ^ 2 - 1 + 2 * Q := by
  linear_combination angular - nullEq - radial

/-- A regular critical point limits twice the squared charge length. -/
theorem crossing (R v K a B : ℝ) (pos : 0 < a) (hit : R = a)
    (traceEq : (R - a) * K = v ^ 2 - 1 + 2 * (B / R)) : 2 * B ≤ a := by
  subst R
  field_simp at traceEq
  nlinarith [mul_nonneg pos.le (sq_nonneg v)]

/-- Flat ends supply a point above the critical sphere and a moving
point. The theorem does not require a chosen minimum or arm symmetry. -/
theorem exclusion (r v h K : ℝ → ℝ) (a B t s : ℝ) (ha : 0 < a)
    (large : a < 2 * B) (outer : a < r t ^ 2) (moving : v s ≠ 0)
    (dr : ∀ x, HasDerivAt r (v x) x) (dv : Differentiable ℝ v)
    (dh : Differentiable ℝ h)
    (traceEq : ∀ x, (r x ^ 2 - a) * K x = v x ^ 2 - 1 + 2 * (B / r x ^ 2))
    (nullEq : ∀ x, r x * (deriv v x - h x * v x) + a * deriv h x = 0)
    (left : Tendsto (fun x => Real.exp (-(r x ^ 2) / (2 * a)) *
      (r x * v x + a * h x)) atBot (𝓝 0))
    (right : Tendsto (fun x => Real.exp (-(r x ^ 2) / (2 * a)) *
      (r x * v x + a * h x)) atTop (𝓝 0)) : False := by
  have cr : Continuous r := continuous_iff_continuousAt.mpr fun x => (dr x).continuousAt
  have above (x : ℝ) : a < r x ^ 2 := by
    by_contra! le
    obtain ⟨y, hy⟩ := intermediate_value_univ x t (cr.pow 2) (show
      a ∈ Set.Icc ((r ^ 2) x) ((r ^ 2) t) from ⟨le, outer.le⟩)
    exact large.not_ge (crossing _ _ _ _ _ ha hy (traceEq y))
  have neg (x : ℝ) : 1 - r x ^ 2 / a < 0 :=
    sub_neg.mpr ((lt_div_iff₀ ha).mpr (by simpa using above x))
  refine DiracAction.twoEnds _ (fun x => Real.exp (-(r x ^ 2) / (2 * a)))
    (fun x => 1 - r x ^ 2 / a) v (fun _ => 0) ?_ (fun _ => Real.exp_pos _)
    (fun x => (neg x).le) (fun _ => le_rfl) left right s (neg s) moving
  intro x
  convert (((dr x).pow 2).neg.div_const (2 * a)).exp.mul
    (((dr x).mul (dv x).hasDerivAt).add ((dh x).hasDerivAt.const_mul a)) using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  field_simp
  linear_combination -2 * a * nullEq x

end
end Relativity.Magnetic
