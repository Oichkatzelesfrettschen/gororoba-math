/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.FermionLift

/-!
# Directional exchange along a Cataldo stress profile

The scalar sector follows the instantaneous exterior prescription. The curve
parameter can track any spacetime direction. This hypothesis fixes a trace
profile, without asserting that an evolving metric has that trace.
-/

@[expose] public section
namespace Relativity.VacuumExchange
open CataldoWormhole
noncomputable section

/-- The vacuum coefficient differentiates along both independent scales. -/
theorem sectorRate {a r : ℝ → ℝ} {t u v : ℝ}
    (da : HasDerivAt a u t) (dr : HasDerivAt r v t)
    (ha : 0 < a t) (hr : 0 < r t) :
    HasDerivAt (fun x => sector (a x) (r x))
      (a t * (r t * (6 * r t + a t) * u - 3 * a t * (4 * r t + a t) * v) /
        (r t ^ 4 * (3 * r t + a t) ^ 2)) t := by
  have hd : 0 < 3 * r t + a t := by positivity
  unfold sector tension
  convert ((((da.pow 2).div (dr.pow 4) (pow_ne_zero 4 hr.ne')).mul dr).div
    ((dr.const_mul 3).add da) hd.ne') using 1
  simp only [Pi.pow_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply]
  field_simp
  ring

/-- The mixed vacuum stress b times the identity contributes db to the
divergence. The other sectors supply its opposite along each direction. -/
theorem exchange {a r : ℝ → ℝ} {t u v j : ℝ}
    (da : HasDerivAt a u t) (dr : HasDerivAt r v t)
    (ha : 0 < a t) (hr : 0 < r t) :
    j + deriv (fun x => sector (a x) (r x)) t = 0 ↔
    j * (r t ^ 4 * (3 * r t + a t) ^ 2) =
      a t * (3 * a t * (4 * r t + a t) * v - r t * (6 * r t + a t) * u) := by
  rw [(sectorRate da dr ha hr).deriv]
  have hd : 0 < 3 * r t + a t := by positivity
  field_simp
  constructor <;> intro h <;> linarith

/-- Along the center curve the exchange rate vanishes at zero scale velocity. -/
theorem movingCenter {a : ℝ → ℝ} {t u : ℝ}
    (da : HasDerivAt a u t) (ha : 0 < a t) :
    deriv (fun x => sector (a x) (a x)) t = -u / (2 * a t ^ 3) := by
  rw [(sectorRate da da ha ha).deriv]
  field_simp
  ring

/-- At fixed throat scale the instantaneous derivative is negative
along a direction of positive areal velocity. -/
theorem outward {a : ℝ} {r : ℝ → ℝ} {t v : ℝ}
    (ha : 0 < a) (hr : 0 < r t) (dr : HasDerivAt r v t) (hv : 0 < v) :
    deriv (fun x => sector a (r x)) t < 0 := by
  rw [(sectorRate (hasDerivAt_const t a) dr ha hr).deriv]
  simp only [mul_zero, zero_sub, mul_neg, neg_div]
  exact neg_neg_of_pos (by positivity)

/-- The algebraic center match uses the target anomaly D = -1/2.
Any solution obeys the polynomial constraint below. Physical weights are positive. -/
theorem center {A m b w α : ℝ}
    (density : (-4 * w - 1) * A + m - b = -1 / 3)
    (radial : -4 * w * A - m + b = -1)
    (angular : -A / 2 + m + b = 5 / 6)
    (flux : 3 * A = α * m) :
    b = 1 / 4 ∧ (24 * w + 3) * A = 4 ∧ (56 * w + 15) * α = 48 := by
  have h : (24 * w + 3) * A = 4 := by linarith
  have hm : (96 * w + 12) * m = 56 * w + 15 := by
    linear_combination (96 * w + 12) * angular + 2 * h - (96 * w + 12) / 4 *
      (-density + radial + 2 * angular)
  refine ⟨by linarith, h, ?_⟩
  linear_combination 12 * h - (96 * w + 12) * flux - α * hm

end
end Relativity.VacuumExchange
