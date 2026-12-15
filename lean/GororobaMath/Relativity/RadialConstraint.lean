/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Radial constraint with additional spherical stress

Use signature (-,+,+,+), proper radial distance in throat radii and positive
lapse N. Write v = r', h = N'/N, K = N''/N and Q = q²/r². Multiply the
three extra orthonormal stresses by r² in Einstein units. The anomaly
coefficient is a, and the cold reduced sector has zero transverse pressure.
The identities are pointwise. A regular continuation also requires control
of the differential equations and the end conditions.
-/

@[expose] public section

namespace Relativity.RadialConstraint

/-- Eliminate the first derivatives using all three Einstein equations. -/
theorem eliminate (r v h dv dh a Q rho p t : ℝ)
    (energy : 1 - v ^ 2 - 2 * r * dv = Q + a * (2 * dh + h ^ 2) + rho)
    (radial : v ^ 2 - 1 + 2 * r * v * h = -Q - a * h ^ 2 + p)
    (angular : r ^ 2 * (dh + h ^ 2) + r * dv + r * v * h = Q + t) :
    (r ^ 2 - a) * (dh + h ^ 2) = (v ^ 2 - 1 + Q) + Q + t + (rho - p) / 2 := by
  linarith only [energy, radial, angular]

/-- A regular crossing needs a negative correction if the uncorrected
numerator stays positive. -/
theorem crossing (r a K W Q correction : ℝ)
    (eq : (r ^ 2 - a) * K = W + Q + correction)
    (critical : r ^ 2 = a) (hw : 0 ≤ W) (hq : 0 < Q) :
    correction ≤ -Q ∧ correction < 0 := by
  rw [critical, sub_self, zero_mul] at eq
  constructor <;> linarith

/-- The radial constraint at a throat allows negative W for nonzero lapse slope. -/
theorem throat (a Q h : ℝ) (ha : 0 < a) (hh : h ≠ 0)
    (radial : -1 = -Q - a * h ^ 2) : Q - 1 < 0 := by
  linarith [mul_pos ha (sq_pos_of_ne_zero hh)]

/-- Completing the radial constraint excludes Q ≥ 1 on the moving inner branch. -/
theorem admissible (r v h a Q : ℝ) (ha : r ^ 2 < a) (hv : 0 < v)
    (radial : v ^ 2 - 1 + 2 * r * v * h = -Q - a * h ^ 2) : Q < 1 := by
  have hp := mul_pos (sub_pos.mpr ha) (sq_pos_of_pos hv)
  have hpos : 0 < a := lt_of_le_of_lt (sq_nonneg r) ha
  by_contra! hn
  nlinarith only [hp, sq_nonneg (a * h + r * v),
    congrArg (fun x : ℝ => a * x) radial, mul_le_mul_of_nonneg_left hn hpos.le]

/-- Local derivative signs under the given source-free equations.
Physical states also satisfy the radial constraint in admissible.
Here W = v² - 1 + Q, and dW denotes its proper radial derivative. -/
theorem outward (r a K W Q v h dv dh dW : ℝ)
    (hr : 0 < r) (ha : r ^ 2 < a) (hw : 0 ≤ W) (hq : 0 < Q)
    (hv : 0 < v) (hh : h < 0)
    (eq : (r ^ 2 - a) * K = W + Q)
    (speed : r * dv = Q - r * (r * K + v * h))
    (lapse : dh = K - h ^ 2)
    (slope : dW = -2 * v * (r * K + v * h)) :
    K < 0 ∧ 0 < dv ∧ dh < 0 ∧ 0 < dW := by
  have hk : K < 0 := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) hn
    linarith
  have hx := add_neg (mul_neg_of_pos_of_neg hr hk) (mul_neg_of_pos_of_neg hv hh)
  refine ⟨hk, ?_, by nlinarith [sq_nonneg h], ?_⟩
  · by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hr.le hn, mul_neg_of_pos_of_neg hr hx]
  · rw [slope]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) hv) hx

/-- The integrated bare null demand density after removing the boundary
term is nonnegative under the scalar coupling slope bound. -/
theorem bareSquare (F d u x : ℝ) (hf : 0 < F) (hd : d ^ 2 ≤ 2 * F) :
    0 ≤ 2 * F * u ^ 2 - 2 * d * x * u + x ^ 2 := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 2 * F by positivity)
  nlinarith only [sq_nonneg (2 * F * u - d * x), mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg x)]

/-- The additional weighted null cost uses x = scalar derivative,
y = logarithmic coupling derivative and u = logarithmic radius derivative. -/
theorem weighted (F x y u : ℝ) (hf : 0 < F) :
    2 * u ^ 2 ≤ 2 * u ^ 2 + x ^ 2 / F + y ^ 2 := by
  linarith [div_nonneg (sq_nonneg x) hf.le, sq_nonneg y]

/-- The fixed Cataldo probe has positive angular potential for l ≥ 1
at coupling 3/2 after a positive common denominator is removed. -/
theorem angular (z L : ℝ) (hz : z ^ 2 ≤ 1) (hl : 2 ≤ L) :
    0 < 2 * L * (3+z ^ 2) - 9 * (1-z ^ 2) ^ 2 := by
  nlinarith [sq_nonneg z, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg z)]

/-- A constant lapse cancels the radial term. The moving transverse
term retains its speed and spatial curvature dependence. -/
theorem ultrastatic (N dN ddN r v boost velocity radial spatial : ℝ)
    (_positive : 0 < N) (_radius : 0 < r)
    (flat : ddN = 0) (constant : dN = 0) (tidal : radial = ddN / N) :
    radial = 0 ∧ boost ^ 2 * (dN * v / (N * r) + velocity ^ 2 * spatial) =
      boost ^ 2 * velocity ^ 2 * spatial := by
  simp [tidal, flat, constant, mul_assoc]

/-- Exchange cancels between vehicle, exhaust and the remaining fields
in a common momentum balance. -/
theorem exchange (body exhaust field thrust load : ℝ)
    (hb : body = thrust + load) (he : exhaust = -thrust) (hf : field = -load) :
    body + exhaust + field = 0 := by
  linarith

/-- Completing the square in a symmetric two-channel kinetic form. -/
theorem kinetic (a b c x y : ℝ) (ha : 0 < a) (det : 0 < a * c - b ^ 2)
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  by_cases hy : y = 0
  · have hx := hne.resolve_right (not_not.mpr hy)
    simpa [hy] using mul_pos ha (sq_pos_of_ne_zero hx)
  apply pos_of_mul_pos_right _ ha.le
  nlinarith only [sq_nonneg (a * x + b * y), mul_pos det (sq_pos_of_ne_zero hy)]

end Relativity.RadialConstraint
