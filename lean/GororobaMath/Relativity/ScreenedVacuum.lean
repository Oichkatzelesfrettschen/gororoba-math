/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.Magnetic

/-!
# Static screened channel at an optical potential maximum

Orient each arm from its remote end toward the evaluation point.
The scalar comparison assumes a positive decaying solution. The
physical application also requires a common local subtraction.
-/

@[expose] public section
namespace Relativity.ScreenedVacuum
open Filter Topology
noncomputable section

/-- The weighted Wronskian with an exponential comparison solution
bounds the inward logarithmic derivative. -/
theorem comparison (u v U : ℝ → ℝ) (w k x : ℝ)
    (du : ∀ t, HasDerivAt u (v t) t)
    (dv : ∀ t, HasDerivAt v ((w ^ 2 + U t) * u t) t)
    (pos : ∀ t, 0 < u t)
    (bound : ∀ t, w ^ 2 + U t ≤ k ^ 2)
    (limit : Tendsto (fun t => Real.exp (k * t) * (v t - k * u t)) atBot (𝓝 0)) :
    v x / u x ≤ k := by
  have d := fun t => (((hasDerivAt_id' t).const_mul k).exp.mul
    ((dv t).sub ((du t).const_mul k)))
  have mono : Antitone (fun t => Real.exp (k * t) * (v t - k * u t)) := by
    apply antitone_of_deriv_nonpos (fun t => (d t).differentiableAt)
    intro t
    rw [(d t).deriv]
    have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (k * t)).le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bound t)) (pos t).le)
    dsimp
    linarith
  have le := ge_of_tendsto limit ((eventually_le_atBot x).mono fun _ h => mono h)
  exact (div_le_iff₀ (pos x)).mpr (sub_nonpos.mp
    (nonpos_of_mul_nonpos_right le (Real.exp_pos _)))

/-- A nonnegative potential bounds the slope from below. -/
theorem lower (u v U : ℝ → ℝ) (w x : ℝ)
    (du : ∀ t, HasDerivAt u (v t) t)
    (dv : ∀ t, HasDerivAt v ((w ^ 2 + U t) * u t) t)
    (pos : ∀ t, 0 < u t)
    (bound : ∀ t, 0 ≤ U t)
    (limit : Tendsto (fun t => Real.exp (w * t) * (v t - w * u t)) atBot (𝓝 0)) :
    w ≤ v x / u x := by
  have d := fun t => (((hasDerivAt_id' t).const_mul w).exp.mul
    ((dv t).sub ((du t).const_mul w)))
  have mono : Monotone (fun t => Real.exp (w * t) * (v t - w * u t)) := by
    apply monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    intro t
    rw [(d t).deriv]
    dsimp
    linarith [mul_nonneg (Real.exp_pos (w * t)).le (mul_nonneg (bound t) (pos t).le)]
  have le := le_of_tendsto limit ((eventually_le_atBot x).mono fun _ h => mono h)
  exact (le_div_iff₀ (pos x)).mpr (sub_nonneg.mp
    (nonneg_of_mul_nonneg_right le (Real.exp_pos _)))

/-- A frozen positive kernel bounds the two-arm reflection product.
The arms may have different logarithmic derivatives. -/
theorem subtraction (l r w k : ℝ) (freq : 0 < w)
    (lo : w ≤ l) (ro : w ≤ r) (lh : l ≤ k) (rh : r ≤ k) :
    0 ≤ (k - w) ^ 2 / (2 * k) - (l - w) * (r - w) / (l + r) := by
  have hl : 0 < l := freq.trans_le lo
  have hr : 0 < r := freq.trans_le ro
  have hk : 0 < k := hl.trans_le lh
  apply sub_nonneg.mpr
  calc
    _ ≤ (k - w) * (r - w) / (k + r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr lh)
        (sub_nonneg.mpr ro)) (add_pos hr freq).le]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr rh)
        (sub_nonneg.mpr (lo.trans lh))) (add_pos hk freq).le]

/-- The radial equation excludes strict flare for a nonnegative
screened correction and nonnegative lapse curvature in log variables. -/
theorem flare (r b a dh correction : ℝ) (radius : 0 < r)
    (central : 0 ≤ a) (lapse : 0 ≤ dh) (sign : 0 ≤ correction)
    (nullEq : r * b + a * dh + correction = 0) : b ≤ 0 := by
  exact nonpos_of_mul_nonpos_right (by linarith [mul_nonneg central lapse]) radius

/-- At simultaneous stationary radius and lapse, the same Wick term W
enters the angular and radial equations. Eliminating it removes the
choice of finite mass scale. R denotes squared radius, x denotes r r'',
d is the scaled screened null correction and c the trace contact. -/
theorem stationary (R x a K d c W Q : ℝ)
    (central : 0 < a) (outside : a ≤ R) (minimum : 0 ≤ x)
    (sign : 0 ≤ d) (contact : c < 1)
    (radial : Q = 1 + d - W - c)
    (angular : R * K + x = Q + W)
    (nullEq : x + a * K + d = 0) : False := by
  have neg : K ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) central
  have loss := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr outside) neg
  linarith

end
end Relativity.ScreenedVacuum
