/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.OpticalStress

@[expose] public section

namespace Relativity.TraceMatching

/- The two coefficients constrain the exterior. Interior balance remains separate. -/

/-- Leading trace expansion coefficient at sign parameter `e`. -/
noncomputable def lead (e A B D K : ℝ) : ℝ :=
  -4 * (1 / 2 + e * D + A + e * B) - K

/-- Next-order trace expansion coefficient at sign parameter `e`. -/
noncomputable def nextTerm (e A B D E F K C : ℝ) : ℝ :=
  let p := 1 / 2 + e * D
  let q := -1 / 8 + e * (E - 2 * D) + F
  let a := A + e * B
  let b := -A - 3 * e * B / 2
  (-18) * p ^ 2 - 36 * q - 32 * a * p - 24 * b - 8 * a ^ 2 - 12 * C * (lead e A B D K + K)

/-- Both ends match the same source exactly for this family of coefficients. -/
theorem trace_vanish_both_signs_iff (A B D E F K C : ℝ) :
    (lead 1 A B D K = 0 ∧ lead (-1) A B D K = 0 ∧
     nextTerm 1 A B D E F K C = 0 ∧ nextTerm (-1) A B D E F K C = 0) ↔
    (A = -(K + 2) / 4 ∧
     D = -B ∧
     E = -B * (2 * K + 21) / 18 ∧
     F = (12 * B ^ 2 - 24 * C * K - K ^ 2 - 8 * K - 12) / 72) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    unfold lead at h1 h2
    have hA : A = -(K + 2) / 4 := by linarith only [h1, h2]
    have hD : D = -B := by linarith only [h1, h2]
    subst A D
    unfold nextTerm lead at h3 h4
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> linarith only [h3, h4]
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    unfold nextTerm lead
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- At the sample, dropping the even correction leaves equal nonzero residuals. -/
theorem missing_even (e : ℝ) (he : e ^ 2 = 1) :
    lead e 1 (1/2) (-1/2) (-6) = 0 ∧
    nextTerm e 1 (1/2) (-1/2) (-1/4) 0 (-6) 0 = 3/2 := by
  unfold nextTerm lead
  constructor
  · ring
  · linarith only [he]

/-- Polynomial factor of the radial derivative after removing the factor v = s/u. -/
noncomputable def gradient (v D E F : ℝ) : ℝ :=
  1 + D*v*(1-v ^ 2)*(3-4*v ^ 2) + E*v*(1-v ^ 2) ^ 2*(3-6*v ^ 2) +
    F*(1-v ^ 2) ^ 2*(2-5*v ^ 2)

/-- The sample keeps the derivative factor positive on the entire compactified interval. -/
theorem sample_gradient (v : ℝ) (hv : v ^ 2 ≤ 1) :
    1/60 ≤ gradient v (-1/2) (-1/4) (1/24) := by
  have ht : |1-v ^ 2| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
  have hw : |v*(1-v ^ 2)| ≤ 2/5 := by
    have h := mul_nonneg (sq_nonneg (v ^ 2-1/3)) (show 0 ≤ 4/3-v ^ 2 by linarith)
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (v*(1-v ^ 2)-2/5), sq_nonneg (v*(1-v ^ 2)+2/5)]
  have h₁ : |3-4*v ^ 2| ≤ 3 := abs_le.mpr (by constructor <;> nlinarith)
  have h₂ : |3-6*v ^ 2| ≤ 3 := abs_le.mpr (by constructor <;> nlinarith)
  have h₃ : |(1-v ^ 2)*(2-5*v ^ 2)| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (v ^ 2-7/10), mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv)]
  have bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  unfold gradient
  linarith only [(abs_le.mp (bound hw h₁)).2, (abs_le.mp (bound (bound hw ht) h₂)).2,
    (abs_le.mp (bound ht h₃)).1]

/-- For x = 1/u and v = s/u, the derivative factors without dividing by v at the throat. -/
theorem radius_derivative (u v x : ℝ → ℝ) (s D E F : ℝ)
    (hu : HasDerivAt u (v s) s) (hv : HasDerivAt v (x s ^ 3) s)
    (hx : HasDerivAt x (-v s * x s ^ 2) s) (h : x s ^ 2 = 1 - v s ^ 2) :
    HasDerivAt (fun t => u t + D * v t ^ 3 * x t + E * v t ^ 3 * x t ^ 3 +
      F * v t ^ 2 * x t ^ 3) (v s * gradient (v s) D E F) s := by
  convert (((hu.add (((hv.pow 3).const_mul D).mul hx)).add
    (((hv.pow 3).const_mul E).mul (hx.pow 3))).add
    (((hv.pow 2).const_mul F).mul (hx.pow 3))) using 1
  unfold gradient
  simp only [Pi.pow_apply]
  let a := x s ^ 2 + (1 - v s ^ 2)
  let b := x s ^ 4 + x s ^ 2 * (1 - v s ^ 2) + (1 - v s ^ 2) ^ 2
  linear_combination -(D * (3 * v s ^ 2 * a - v s ^ 4) +
    E * (3 * v s ^ 2 * b - 3 * v s ^ 4 * a) +
    F * (2 * v s * b - 3 * v s ^ 3 * a)) * h

end Relativity.TraceMatching
