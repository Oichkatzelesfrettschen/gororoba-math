/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoMatching
public import GororobaMath.Analysis.CataldoFlux
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Rotation of the running index and the neutral amplitude

The principal logarithm fixes the angular factor. Euler reflection removes
the alternating Gamma sign and cancels the sine in the width coefficient.
-/

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
noncomputable section

def neutralRatio (m : ℝ) := (2 : ℝ) ^ (-2 * m) * Real.Gamma (-m) / Real.Gamma m

def angular (m : ℝ) : ℂ :=
  ((3 : ℝ) ^ (-m) : ℝ) * exp (((Real.pi * m : ℝ) : ℂ) * I)

def amplitude (P m : ℝ) : ℂ := ((P * neutralRatio m : ℝ) : ℂ) * angular m

theorem neutral_ratio (m : ℝ) :
    (neutralRatio m : ℂ) = 2 ^ (-2 * (m : ℂ)) * Gamma (-↑m) / Gamma m := by
  unfold neutralRatio
  rw [ofReal_div, ofReal_mul, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [ofReal_mul, ofReal_neg, ofReal_ofNat, ← Gamma_ofReal]

theorem principal_rotation {k : ℝ} (hk : 0 < k) (v m : ℝ) :
    Physical.rotated k ^ (2 * (v : ℂ)) =
      ((k ^ (2 * m) : ℝ) : ℂ) * angular v *
        (Real.exp (2 * (v - m) * Real.log k) : ℂ) := by
  have h : 0 < k / Real.sqrt 3 := by positivity
  have hn : Physical.rotated k ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr h.ne')
  rw [cpow_def_of_ne_zero hn, Physical.rotated, log_mul_ofReal _ h _ I_ne_zero, log_I,
    Real.log_div hk.ne' (by positivity), Real.log_sqrt (by norm_num),
    angular, Real.rpow_def_of_pos hk, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  simp only [ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

theorem angle_signs {m : ℝ} (lo : 2 < m) (hi : m < 5 / 2) :
    0 < Real.sin (Real.pi * m) ∧ 0 < Real.cos (Real.pi * m) := by
  have a := mul_lt_mul_of_pos_left lo Real.pi_pos
  have b := mul_lt_mul_of_pos_left hi Real.pi_pos
  rw [← Real.sin_sub_two_pi, ← Real.cos_sub_two_pi]
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩⟩

theorem reflected_factor {m : ℝ} (lo : 2 < m) (hi : m < 5 / 2) :
    neutralRatio m * 3 ^ (-m) * Real.sin (Real.pi * m) =
      -(2 ^ (-2 * m) * 3 ^ (-m) * Real.pi / (Real.Gamma m * Real.Gamma (1 + m))) ∧
    neutralRatio m * 3 ^ (-m) * Real.sin (Real.pi * m) < 0 := by
  have s := (angle_signs lo hi).1
  have p := Real.Gamma_pos_of_pos (show 0 < m by linarith)
  have q := Real.Gamma_pos_of_pos (show 0 < 1 + m by linarith)
  have h := Real.Gamma_mul_Gamma_one_sub (-m)
  rw [sub_neg_eq_add, mul_neg, Real.sin_neg, div_neg] at h
  rw [← neg_div] at h
  have e := (eq_div_iff s.ne').mp h
  suffices eq : neutralRatio m * 3 ^ (-m) * Real.sin (Real.pi * m) =
      -(2 ^ (-2 * m) * 3 ^ (-m) * Real.pi / (Real.Gamma m * Real.Gamma (1 + m))) by
    exact ⟨eq, eq.trans_lt (neg_neg_of_pos (by positivity))⟩
  unfold neutralRatio
  calc
    _ = 2 ^ (-2 * m) * 3 ^ (-m) * (Real.Gamma (-m) * Real.Gamma (1 + m) *
        Real.sin (Real.pi * m)) / (Real.Gamma m * Real.Gamma (1 + m)) := by
      field_simp
    _ = _ := by rw [e]; ring

theorem amplitude_parts (P m : ℝ) :
    (amplitude P m).re = P * neutralRatio m * 3 ^ (-m) * Real.cos (Real.pi * m) ∧
    (amplitude P m).im = P * (neutralRatio m * 3 ^ (-m) * Real.sin (Real.pi * m)) := by
  simp only [amplitude, angular, mul_re, mul_im, ofReal_im, ofReal_re,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul, add_zero, sub_zero]
  constructor <;> ring

theorem positive_prefactor {m S P q : ℝ} (lo : 2 < m) (hi : m < 5 / 2)
    (hw : 3 * S * P / 2 = 2 * m) (hs : 0 < q / S) :
    0 < -(amplitude P m).im / q := by
  rw [(amplitude_parts P m).2]
  exact width_sign (by linarith : 0 < m) hw hs (reflected_factor lo hi).2

theorem slope_error {Y k q B : ℝ} {F D : ℝ → ℝ} (hy : 0 < Y) (hk : 0 < k)
    (h0 : F 0 = 0) (hc : ContinuousOn F (Icc 0 Y))
    (hd : ∀ y ∈ Ioo 0 Y, HasDerivAt F (D y) y)
    (hb : ∀ y ∈ Ioo 0 Y, |D y - q| ≤ k ^ 2 * B) :
    ∃ d : ℝ, F Y = Y * (q + k ^ 2 * d) ∧ |d| ≤ B := by
  obtain ⟨y,hy',e⟩ := exists_hasDerivAt_eq_slope F D hy hc hd
  rw [h0, sub_zero, sub_zero, eq_div_iff hy.ne'] at e
  refine ⟨(D y - q) / k ^ 2, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (pow_ne_zero 2 hk.ne'), add_sub_cancel, ← e, mul_comm]
  · rw [abs_div, abs_of_pos (pow_pos hk 2), div_le_iff₀ (pow_pos hk 2), mul_comm B]
    exact hb y hy'

/-- The scaled complex frequency may approach the axis from either side.
Its bounded principal logarithm contributes zero on the logarithmic scale. -/
theorem path_phase {u R : ℝ → ℂ} {γ : ℝ}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 (Physical.rotated 1)))
    (hr : Tendsto (fun k => 2 * R k) (𝓝[>] 0) (𝓝 (γ : ℂ))) :
    Tendsto (fun k : ℝ => 2 * ((k : ℂ) * u k) ^ 2 * R k * log ((k : ℂ) * u k) /
      ((logScale k : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (-(γ : ℂ) / 3)) := by
  have cut : Physical.rotated 1 ∈ slitPlane := by
    right
    simp only [Physical.rotated, I_mul_im, ofReal_re]
    positivity
  have hl := (differentiableAt_log cut).continuousAt.tendsto.comp hu
  have inv := (continuous_ofReal.tendsto _).comp Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  rw [ofReal_zero] at inv
  have h := ((hu.pow 2).mul hr).mul ((hl.mul inv).const_add 1)
  rw [Physical.rotated_square, mul_zero, add_zero, mul_one] at h
  push_cast at h
  rw [show -(1 ^ 2 / 3 : ℂ) * γ = -(γ : ℂ) / 3 by ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, hu.eventually (isOpen_slitPlane.mem_nhds cut),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with k hk hku h1
  have pos : 0 < k := hk
  have kn := ofReal_ne_zero.mpr pos.ne'
  have ln := ofReal_ne_zero.mpr (Real.log_neg pos h1).ne
  simp only [Function.comp_apply, logScale, log_ofReal_mul pos (slitPlane_ne_zero hku),
    Pi.inv_apply, ofReal_inv, ofReal_mul, ofReal_pow]
  field_simp

def linearRate (m : ℝ) := (4 / 3) * Real.pi / (2 * Real.sqrt 3) * Real.tan (Real.pi * m)

def mainTerm (P m : ℝ) (ν μ : ℝ → ℝ) (k : ℝ) : ℂ :=
  (1 + I * (linearRate m : ℂ) * k) * amplitude P m * (Real.exp (carrierLog ν μ k) : ℂ)

/-- Combine the two unnormalized errors before dividing by the slope.
The error in each channel uses its own scale. -/
theorem normalized_width {m S P q γ B D : ℝ} {ν μ Y : ℝ → ℝ} {Q T : ℝ → ℂ}
    (lo : 2 < m) (hi : m < 5 / 2) (hw : 3 * S * P / 2 = 2 * m) (hs : 0 < q / S)
    (phase : Tendsto (fun k => 2 * (ν k - μ k) / (-(k ^ 2 / 3))) (𝓝[>] 0) (𝓝 γ))
    (zero : ∀ᶠ k in 𝓝[>] (0 : ℝ), Q k + T k = 0)
    (slope : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < Y k ∧ |(Q k).im / Y k - q| ≤ k ^ 2 * D)
    (err : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ‖T k / ((k ^ (2 * μ k) : ℝ) : ℂ) - mainTerm P m ν μ k‖ ≤ k ^ 2 * B) :
    0 < -(amplitude P m).im / q ∧
    Tendsto (fun k => (Y k / k ^ (2 * μ k) / (-(amplitude P m).im / q) - 1 -
      ((4 / 3) * Real.pi / (2 * Real.sqrt 3)) * k) / logScale k)
      (𝓝[>] 0) (𝓝 (-γ / 3)) := by
  have pos := positive_prefactor lo hi hw hs
  have hq : q ≠ 0 := by intro h; rw [h, div_zero] at pos; exact lt_irrefl _ pos
  have ha : (amplitude P m).im ≠ 0 := by
    intro h
    rw [h, neg_zero, zero_div] at pos
    exact lt_irrefl _ pos
  have rate := rotation_slope (amplitude P m) (P * neutralRatio m * 3 ^ (-m))
    (Real.pi * m) (linearRate m) (4 / 3) (angle_signs lo hi).2.ne' ha rfl
    (amplitude_parts P m).1 (by rw [(amplitude_parts P m).2]; ring)
  let W := fun k : ℝ => k ^ (2 * μ k)
  let d := fun k : ℝ => ((Q k).im / Y k - q) / k ^ 2
  let e := fun k : ℝ => (T k / (W k : ℂ) - mainTerm P m ν μ k) / (k : ℂ) ^ 2
  refine ⟨pos,?_⟩
  rw [← rate]
  apply boundary_width Y W d ν μ Q T e (amplitude P m) q (linearRate m) γ
    (max (B / |(amplitude P m).im|) (D / |q|)) hq ha phase
  · filter_upwards [slope,err,self_mem_nhdsWithin] with k h t hk
    have p : 0 < k := hk
    have be : ‖e k‖ ≤ B := by
      unfold e
      rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs,
        abs_of_pos p, div_le_iff₀ (pow_pos p 2), mul_comm B]
      exact t
    have bd : |d k| ≤ D := by
      unfold d
      rw [abs_div, abs_of_pos (pow_pos p 2), div_le_iff₀ (pow_pos p 2), mul_comm D]
      exact h.2
    rw [abs_div, abs_div]
    exact ⟨le_max_of_le_left (div_le_div_of_nonneg_right
      ((abs_im_le_norm _).trans be) (abs_nonneg _)),
      le_max_of_le_right (div_le_div_of_nonneg_right bd (abs_nonneg _))⟩
  · filter_upwards [zero,self_mem_nhdsWithin] with k h hk
    exact ⟨(Real.rpow_pos_of_pos hk _).ne', h⟩
  · filter_upwards [slope,self_mem_nhdsWithin] with k h hk
    unfold d
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hk)), add_sub_cancel,
      mul_div_cancel₀ _ h.1.ne']
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have kn := ofReal_ne_zero.mpr (ne_of_gt hk)
    have wn := ofReal_ne_zero.mpr (show W k ≠ 0 from (Real.rpow_pos_of_pos hk _).ne')
    change T k = (W k : ℂ) * (mainTerm P m ν μ k + (k : ℂ) ^ 2 * e k)
    unfold e
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 kn), add_sub_cancel, mul_div_cancel₀ _ wn]

/-- Subtracting a multiple of the minus column removes the singular
part of the plus column. The determinant survives both this subtraction
and reciprocal changes of scale in its two columns. -/
theorem throat_identity {f p g q V X Z : ℝ → ℝ} {S P m c : ℝ}
    (hf : ∀ x > 0, HasDerivAt f (p x) x ∧ HasDerivAt p (V x * f x) x)
    (hg : ∀ x > 0, HasDerivAt g (q x) x ∧ HasDerivAt q (V x * g x) x)
    (hx : ∀ᶠ x in 𝓝[>] (0 : ℝ), X x ≠ 0)
    (hz : ∀ᶠ x in atTop, Z x ≠ 0)
    (a : Tendsto (fun x => X x * f x) (𝓝[>] 0) (𝓝 S))
    (b : Tendsto (fun x => X x * (x * p x)) (𝓝[>] 0) (𝓝 (-S / 4)))
    (d : Tendsto (fun x => (g x - c * f x) / (x * X x)) (𝓝[>] 0) (𝓝 P))
    (e : Tendsto (fun x => (q x - c * p x) / X x) (𝓝[>] 0) (𝓝 (5 * P / 4)))
    (i : Tendsto (fun x => Z x * f x) atTop (𝓝 1))
    (j : Tendsto (fun x => Z x * (x * p x)) atTop (𝓝 (1 / 2 - m)))
    (l : Tendsto (fun x => g x / (x * Z x)) atTop (𝓝 1))
    (n : Tendsto (fun x => q x / Z x) atTop (𝓝 (1 / 2 + m))) :
    3 * S * P / 2 = 2 * m := by
  let W := fun x => f x * q x - p x * g x
  have hw (x : ℝ) (h : 0 < x) : HasDerivAt W 0 x := by
    convert ((hf x h).1.mul (hg x h).2).sub ((hf x h).2.mul (hg x h).1) using 1
    ring
  have eq (x : ℝ) (h : 0 < x) : W x = W 1 :=
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (f := W) (fun t ht => (hw t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hw t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffOn t ht)]
        simp) h zero_lt_one
  have near : Tendsto (fun _ : ℝ => W 1) (𝓝[>] 0) (𝓝 (3 * S * P / 2)) := by
    have lim := (a.mul e).sub (b.mul d)
    rw [show S * (5 * P / 4) - -S / 4 * P = 3 * S * P / 2 by ring] at lim
    apply lim.congr'
    filter_upwards [hx,self_mem_nhdsWithin] with x h pos
    have h0 : 0 < x := pos
    rw [← eq x h0]
    unfold W
    field_simp
    ring
  have far : Tendsto (fun _ : ℝ => W 1) atTop (𝓝 (2 * m)) := by
    have lim := (i.mul n).sub (j.mul l)
    rw [show 1 * (1 / 2 + m) - (1 / 2 - m) * 1 = 2 * m by ring] at lim
    apply lim.congr'
    filter_upwards [hz,eventually_gt_atTop 0] with x h pos
    rw [← eq x pos]
    unfold W
    field_simp
  exact (tendsto_nhds_unique near tendsto_const_nhds).trans
    (tendsto_nhds_unique tendsto_const_nhds far)

/-- Keep the off-axis displacement, the analytic connection remainder
and the changing angular amplitude separate until the last estimate. -/
theorem product_error {T R U V A J : ℂ} {k B C D M L : ℝ}
    (off : ‖T - R * U‖ ≤ k ^ 2 * B)
    (jet : ‖U - J‖ ≤ k ^ 2 * C) (amp : ‖R - A‖ ≤ k ^ 2 * D)
    (hr : ‖R‖ ≤ M) (hj : ‖J‖ ≤ L) (model : V = A * J) :
    ‖T - V‖ ≤ k ^ 2 * (B + M * C + D * L) := by
  have x := mul_le_mul hr jet (norm_nonneg _) ((norm_nonneg _).trans hr)
  have y := mul_le_mul amp hj (norm_nonneg _) ((norm_nonneg _).trans amp)
  rw [model, show T - A * J = (T - R * U) + R * (U - J) + (R - A) * J by ring]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [norm_mul, norm_mul]
  linarith

theorem neutral_amplitude {m k : ℝ} (P : ℝ) (hk : 0 < k) {g : ℂ}
    (hg : g = 2 ^ (-2 * (m : ℂ)) * Gamma (-↑m) / Gamma m) :
    P * Physical.rotated k ^ (2 * (m : ℂ)) * g =
      ((k ^ (2 * m) : ℝ) : ℂ) * amplitude P m := by
  rw [principal_rotation hk m m, sub_self, mul_zero, zero_mul, Real.exp_zero,
    ofReal_one, hg, ← neutral_ratio, amplitude, ofReal_mul]
  ring

end
end GororobaMath.Cataldo
