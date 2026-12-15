/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.StaticLapse

/-!
# Stress tests at a static extremum and a distant end

Use signature (-,+,+,+). The leading cylinder relation in arXiv:1809.06202,
equation (30), and the free massless spinor coefficient in arXiv:1008.1433,
equation (5.25), enter as separate inputs. The results test their consequences.
-/

@[expose] public section
namespace Relativity.StressLimits
open scoped Topology

/-- A component with zero radial null sum leaves the entire flare test to
the remainder. Both field equations concern the total stress. -/
theorem cylinderLimit (r e ρ p u v : ℝ) (hr : 0 < r) (cold : ρ + p = 0)
    (energy : r ^ 2 * (ρ + u) = 1 - (0 : ℝ) ^ 2 - 2 * r * e)
    (radial : r ^ 2 * (p + v) = -1) :
    0 < e ↔ u + v < 0 := by
  rw [StaticLapse.radialFlare r 0 e (ρ + u) (p + v) hr rfl energy radial]
  constructor <;> intro h <;> linarith

/-- At a positive static extremum, the remaining scaled null sum
must supply the full curvature term even when radial pressure matches. -/
theorem residualBudget (r e ρ p u v : ℝ) (_hr : 0 < r) (cold : ρ + p = 0)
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

/-- An independent absolute error bound on the cylinder null sum
still requires a negative remainder if the flare exceeds that error. -/
theorem remainderBound (r e ρ p u v δ : ℝ) (hr : 0 < r)
    (energy : r ^ 2 * (ρ + u) = 1 - 2 * r * e)
    (radial : r ^ 2 * (p + v) = -1) (budget : |ρ + p| ≤ δ)
    (margin : r * δ < 2 * e) : u + v < 0 := by
  have lower := (abs_le.mp budget).1
  apply neg_of_mul_neg_right _ (sq_nonneg r)
  linarith [mul_le_mul_of_nonneg_left lower (sq_nonneg r), mul_lt_mul_of_pos_left margin hr]

/-- On one outward arm v = dr/ds, dv = dv/ds and dy = d(v²)/dr.
The chain rule cancels the positive speed. At equal r the last
parenthesis agrees for both arms carrying the same squared charge Qr². -/
theorem armEquation (r v h Q K dv dy : ℝ) (_hr : 0 < r) (hv : 0 < v)
    (chain : v * dy = 2 * v * dv) (speed : dv = Q / r - r * K - v * h)
    (curvature : (r ^ 2 - 1) * K = v ^ 2 - 1 + 2 * Q) :
    (1 - r ^ 2) * dy =
      2 * r * v ^ 2 + (1 - r ^ 2) * (2 * r * v ^ 2 - 2 * (v * (h + r * v))) +
      (2 * (1 - r ^ 2) * (Q / r) + 2 * r * (-1 + 2 * Q)) := by
  have hdy : dy = 2 * dv := by
    apply mul_left_cancel₀ hv.ne'
    linarith
  rw [hdy, speed]
  linear_combination 2 * r * curvature

/-- The derivative of the integrating factor with respect to radius. -/
theorem weightDerivative (r : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x ^ 2) * Real.exp (-(x ^ 2)))
      (-2 * r * (2 - r ^ 2) * Real.exp (-(r ^ 2))) r := by
  have sq := (hasDerivAt_id' r).pow 2
  convert (sq.const_sub 1).mul sq.neg.exp using 1
  simp only [neg_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, Pi.neg_apply,
    Pi.pow_apply, mul_neg]
  ring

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

/-- Along a differentiable arm, the squared speed profile in radius
agrees locally with the squared proper-distance derivative. -/
theorem armChain (R v y : ℝ → ℝ) (s dv dy : ℝ)
    (radius : HasDerivAt R (v s) s) (speed : HasDerivAt v dv s)
    (profile : HasDerivAt y dy (R s))
    (along : ∀ᶠ x in 𝓝 s, y (R x) = v x ^ 2) :
    v s * dy = 2 * v s * dv := by
  have h : HasDerivAt (fun x => v x ^ 2) (dy * v s) s :=
    (profile.comp s radius).congr_of_eventuallyEq (Filter.EventuallyEq.symm along)
  have eq := h.unique (speed.pow 2)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at eq
  linarith

/-- Compare two squared speed profiles at a common positive inner radius.
The charge term Q must agree there. Each chain equation can be obtained
from armChain. This derivative gives a local sign test only. -/
theorem compareArms (y z : ℝ → ℝ) (r v u h g Q K L dv du dy dz : ℝ)
    (hr : 0 < r) (inner : r ^ 2 < 1) (hv : 0 < v) (hu : 0 < u)
    (first : HasDerivAt y dy r) (second : HasDerivAt z dz r)
    (yr : y r = v ^ 2) (zr : z r = u ^ 2)
    (cy : v * dy = 2 * v * dv) (cz : u * dz = 2 * u * du)
    (sy : dv = Q / r - r * K - v * h) (sz : du = Q / r - r * L - u * g)
    (ky : (r ^ 2 - 1) * K = v ^ 2 - 1 + 2 * Q)
    (kz : (r ^ 2 - 1) * L = u ^ 2 - 1 + 2 * Q) :
    HasDerivAt (fun x => (1 - x ^ 2) * Real.exp (-(x ^ 2)) * (y x - z x))
      (-2 * ((1 - r ^ 2) * Real.exp (-(r ^ 2))) *
        (v * (h + r * v) - u * (g + r * u))) r := by
  have left := armEquation r v h Q K dv dy hr hv cy sy ky
  have right := armEquation r u g Q L du dz hr hu cz sz kz
  have eq := weightedDifference r _ _ _ _ _ _ _ ((1 - r ^ 2) * Real.exp (-(r ^ 2)))
    (-2 * r * (2 - r ^ 2) * Real.exp (-(r ^ 2))) inner left right (by ring)
  rw [← eq, ← yr, ← zr]
  exact (weightDerivative r).mul (first.sub second)

end Relativity.StressLimits
