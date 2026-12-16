/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.ScreenedVacuum

/-!
# Two-ended balance without reflection symmetry

The scaled residual includes all radial null loads outside the free
conformal sector. Its sign can change along either arm.
-/

@[expose] public section
namespace Relativity.Asymmetric
open Filter Topology
noncomputable section

/-- A second weight completes the square in the two log gradients. -/
theorem flux (r v h N : ℝ → ℝ) (a x b k m : ℝ)
    (dr : HasDerivAt r (v x) x) (dv : HasDerivAt v b x)
    (dh : HasDerivAt h k x) (dn : HasDerivAt N (h x * N x) x)
    (rad : 0 < r x) (lapse : 0 < N x)
    (balance : r x * (b - h x * v x) + a * k + m = 0) :
    HasDerivAt (fun t => (r t * v t + a * h t) / (r t ^ 2 * N t))
      (1 / (r x ^ 2 * N x) * ((a - r x ^ 2) * (v x / r x) ^ 2 -
        (a * (h x + v x / r x) ^ 2 + m))) x := by
  convert (((dr.mul dv).add (dh.const_mul a)).div ((dr.pow 2).mul dn)
    (show r x ^ 2 * N x ≠ 0 by positivity)) using 1
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  field_simp
  linear_combination -r x ^ 2 * balance

/-- A residual with a primitive returning to the same value cannot
support both ends above threshold. The pointwise sign stays free. -/
theorem obstruction (F M w R u H m : ℝ → ℝ) (a s : ℝ)
    (ha : 0 ≤ a) (weight : ∀ x, 0 < w x)
    (outside : ∀ x, a ≤ R x) (strict : a < R s) (motion : u s ≠ 0)
    (df : ∀ x, HasDerivAt F (w x * ((a - R x) * u x ^ 2 -
      (a * (H x + u x) ^ 2 + m x))) x)
    (dm : ∀ x, HasDerivAt M (w x * m x) x)
    (left : Tendsto (F + M) atBot (𝓝 0))
    (right : Tendsto (F + M) atTop (𝓝 0)) : False := by
  refine DiracAction.twoEnds (F + M) w (fun x => a - R x) u
    (fun x => a * (H x + u x) ^ 2) ?_ weight
    (fun x => sub_nonpos.mpr (outside x))
    (fun x => mul_nonneg ha (sq_nonneg _)) left right s
    (sub_neg.mpr strict) motion
  intro x
  convert (df x).add (dm x) using 1
  ring

/-- At a radius minimum with possibly nonstationary lapse, eliminate
the common Wick term. Extra pressures and half the radial null sum
enter separate projections. -/
theorem projection (R x a K h d c W Q p t n : ℝ)
    (radial : Q = 1 - a * h ^ 2 + d - W - c + p)
    (angular : R * K + x = Q + W + t)
    (nullEq : x + a * (K - h ^ 2) + d + n = 0) :
    (a - R) * x = a * (1 - c + p + t) + (a + R) * d +
      R * n - a * (a + R) * h ^ 2 := by
  linear_combination a * radial + a * angular - R * nullEq

end
end Relativity.Asymmetric
