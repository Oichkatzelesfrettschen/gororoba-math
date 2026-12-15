/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.StaticLapse
public import GororobaMath.Relativity.RadialConstraint

/-!
# Stress tests at a static extremum and a distant end

Use signature (-,+,+,+). The leading cylinder relation in arXiv:1809.06202,
equation (30), and the free massless spinor coefficient in arXiv:1008.1433,
equation (5.25), enter as separate inputs. The results test their consequences.
-/

@[expose] public section
namespace Relativity.StressLimits

/-- A component with zero radial null sum leaves the entire flare test to
the remainder. Both field equations concern the total stress. -/
theorem cylinderLimit (r e ρ p u v : ℝ) (hr : 0 < r) (cold : ρ + p = 0)
    (energy : r ^ 2 * (ρ + u) = 1 - (0 : ℝ) ^ 2 - 2 * r * e)
    (radial : r ^ 2 * (p + v) = -1) :
    0 < e ↔ u + v < 0 := by
  rw [StaticLapse.radialFlare r 0 e (ρ + u) (p + v) hr rfl energy radial]
  constructor <;> intro h <;> linarith

/-- With unit lapse at a static extremum, the remaining scaled null sum
must supply the full curvature term even when radial pressure matches. -/
theorem residualBudget (r e ρ p u v : ℝ) (cold : ρ + p = 0)
    (energy : r ^ 2 * (ρ + u) = 1 - 2 * r * e)
    (radial : r ^ 2 * (p + v) = -1) :
    r ^ 2 * (u + v) = -2 * r * e := by
  linear_combination energy + radial - r ^ 2 * cold

/-- Convert the mixed diagonal k(4,2,-3,-3) to orthonormal energy,
then project onto the null sum and the unscaled crossing combination. -/
theorem spinorProjection (k ρ p t : ℝ) (time : -ρ = 4 * k)
    (radial : p = 2 * k) (angular : t = -3 * k) :
    ρ + p = -2 * k ∧ t + (ρ - p) / 2 = -6 * k ∧ -ρ + p + 2 * t = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A pressure bounded by M/r⁵ cannot reproduce the Cataldo pressure
beyond M/a². The bound applies to the entire proposed pressure. -/
theorem tailMismatch (a M r p : ℝ) (ha : 0 < a) (hr : 0 < r)
    (far : M / a ^ 2 < r) (bound : |p| * r ^ 5 ≤ M) :
    -(a ^ 2) / r ^ 4 < p := by
  have hx := (div_lt_iff₀ (by positivity : 0 < a ^ 2)).mp far
  have hy := mul_le_mul_of_nonneg_right (neg_le_abs p) (pow_nonneg hr.le 5)
  apply (div_lt_iff₀ (by positivity : 0 < r ^ 4)).mpr
  apply lt_of_mul_lt_mul_right _ hr.le
  linarith

/-- Local cancellation in the comparison of two monotone arms.
Here y is squared speed, u is lapse slope plus radius times speed,
and j denotes speed times u. The weight is (1-r²) exp(-r²).
The identity assumes the radial equations and the weight derivative.
It leaves global continuation and branch matching open. -/
theorem weightedDifference (r y z dy dz j k q w dw : ℝ) (inner : r ^ 2 < 1)
    (left : (1 - r ^ 2) * dy = 2 * r * y + (1 - r ^ 2) * (2 * r * y - 2 * j) + q)
    (right : (1 - r ^ 2) * dz = 2 * r * z + (1 - r ^ 2) * (2 * r * z - 2 * k) + q)
    (weight : (1 - r ^ 2) * dw = -2 * r * (2 - r ^ 2) * w) :
    dw * (y - z) + w * (dy - dz) = -2 * w * (j - k) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr inner.ne')
  linear_combination w * left - w * right + (y - z) * weight

end Relativity.StressLimits
