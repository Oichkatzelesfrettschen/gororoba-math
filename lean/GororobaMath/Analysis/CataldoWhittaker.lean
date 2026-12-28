/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Whittaker connection for the pure Coulomb tail

The nonintegral Tricomi definition uses two regularized confluent series.
Removing the lower power leaves a continuous column and a second column
that vanishes to order 2μ. Their unit leading terms determine both
coefficients uniquely. The frequency derivative keeps μ fixed.
-/

@[expose] public section

open Complex Filter Topology
namespace GororobaMath.Cataldo

noncomputable section

private theorem strip {s : ℂ} {j : ℤ} (lo : (j : ℝ) < s.re)
    (hi : s.re < (j : ℝ) + 1) : ∀ n : ℤ, s ≠ n := by
  intro n h
  subst s
  simp only [intCast_re] at lo hi
  have h₁ : j < n := by exact_mod_cast lo
  have h₂ : n < j + 1 := by exact_mod_cast hi
  omega

private theorem regular {s : ℂ} (h : ∀ n : ℤ, s ≠ n) : ∀ m : ℕ, s ≠ -m := by
  intro m
  simpa using h (- (m : ℤ))

def whittakerShift (κ : ℂ) := 2 / 3 * κ

def argW (μ κ : ℂ) := 1 / 2 + μ + whittakerShift κ

def seriesW (μ κ z : ℂ) :=
  regularizedHGFun {argW μ κ} {1 + 2 * μ} z

/-- Unit leading term after removal of the radial power in the M column. -/
def coulombUnit (μ κ y : ℂ) :=
  exp (-y) * Gamma (1 + 2 * μ) * seriesW μ κ (2 * y)

/-- Every coefficient of the regularized confluent series, including the
exponential and the gamma factor that restore the unit column. -/
theorem coulomb_series (ν κ y : ℂ) :
    HasSum (fun n : ℕ => exp (-y) * Gamma (1 + 2 * ν) *
      ((2 * y) ^ n * (Polynomial.eval (1 / 2 + ν + 2 / 3 * κ) (ascPochhammer ℂ n) /
        (n.factorial * Gamma (1 + 2 * ν + n))))) (coulombUnit ν κ y) := by
  have h := (regularizedHGFunSeries {argW ν κ} {1 + 2 * ν}).hasSum (x := 2 * y)
    (by rw [radius_regularizedHGFunSeries_eq_top (by simp)]; simp)
  unfold coulombUnit seriesW regularizedHGFun
  apply HasSum.mul_left
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, regularizedHGFunSeries_coeff,
    smul_eq_mul, regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
    argW, whittakerShift] using h

theorem coulombUnit_at_zero {μ κ : ℂ} (h : Gamma (1 + 2 * μ) ≠ 0) :
    ContinuousAt (coulombUnit μ κ) 0 ∧ coulombUnit μ κ 0 = 1 := by
  constructor
  · have hs : ContinuousAt (seriesW μ κ) 0 :=
      (analyticAt_regularizedHGFun_of_card_le (a := {argW μ κ}) (b := {1 + 2 * μ})
        (by simp) 0).continuousAt
    unfold coulombUnit
    exact ContinuousAt.mul (by fun_prop)
      (ContinuousAt.comp_of_eq hs (by fun_prop) (by simp))
  · simp [coulombUnit, seriesW, regularizedHGFun_zero, regularizedHGFunCoeff, h]

/-- Tricomi U with parameters A and 1+d, after multiplication by z^d.
The sine factor and the order of subtraction fix the connection sign. -/
def scaledTricomi (μ κ z : ℂ) :=
  (Real.pi : ℂ) / sin (Real.pi * (1 + 2 * μ)) *
    (z ^ (2 * μ) * seriesW μ κ z / Gamma (argW (-μ) κ) -
      seriesW (-μ) κ z / Gamma (argW μ κ))

/-- The carrier-normalized W at 2y after division by y^(1 / 2−μ). -/
def reducedWhittaker (μ κ y : ℂ) :=
  (2 : ℂ) ^ whittakerShift κ * exp (-y) * 2 ^ (1 / 2 - μ) * scaledTricomi μ κ (2 * y)

/-- Whittaker W with first index −2κ/3. The quotient restores U
from the scaled Tricomi series on the positive axis. -/
def coulombW (μ κ z : ℂ) :=
  exp (-(z / 2)) * z ^ (1 / 2 + μ) * (scaledTricomi μ κ z / z ^ (2 * μ))

/-- Restoring the radial power gives the same W for every positive radius. -/
theorem whittaker_scale (μ κ : ℂ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (1 / 2 - μ) * reducedWhittaker μ κ y =
      (2 : ℂ) ^ whittakerShift κ * coulombW μ κ (2 * y) := by
  have hn : (2 : ℂ) * y ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hy.ne')
  have hc : ((2 : ℂ) * y) ^ (1 / 2 + μ) =
      (2 * (y : ℂ)) ^ (1 / 2 - μ) * (2 * (y : ℂ)) ^ (2 * μ) := by
    rw [← cpow_add _ _ hn]
    ring_nf
  have ht := ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2) (y : ℂ) (1 / 2 - μ)
  push_cast at ht
  unfold reducedWhittaker coulombW
  rw [hc, ht, show (2 : ℂ) * y / 2 = y by ring]
  have hd : ((2 : ℂ) * y) ^ (2 * μ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hn)
  simp only [mul_assoc, mul_div_cancel₀ _ hd]
  ring

/-- Coefficient of y^(1 / 2+μ). Reversing μ gives the lower coefficient. -/
def whittakerCoeff (μ κ : ℂ) :=
  (2 : ℂ) ^ whittakerShift κ * 2 ^ (1 / 2 + μ) * Gamma (-2 * μ) / Gamma (argW (-μ) κ)

def whittakerRatio (μ κ : ℂ) := whittakerCoeff μ κ / whittakerCoeff (-μ) κ

-- The statement keeps `0 ≤ y`, which the proof no longer reads.
set_option linter.unusedVariables false in
theorem whittaker_connection (μ κ : ℂ) (y : ℝ) (hy : 0 ≤ y) :
    reducedWhittaker μ κ y = whittakerCoeff (-μ) κ * coulombUnit (-μ) κ y +
      whittakerCoeff μ κ * (y : ℂ) ^ (2 * μ) * coulombUnit μ κ y := by
  have hp := Gamma_mul_Gamma_one_sub (1 + 2 * μ)
  rw [show 1 - (1 + 2 * μ) = -2 * μ by ring] at hp
  have hm := Gamma_mul_Gamma_one_sub (2 * μ)
  have hs : sin (Real.pi * (1 + 2 * μ)) = -sin (Real.pi * (2 * μ)) := by
    rw [mul_add, mul_one, add_comm, sin_add_pi]
  have hc : (2 : ℂ) ^ (1 / 2 + μ) = 2 ^ (1 / 2 - μ) * 2 ^ (2 * μ) := by
    rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    ring_nf
  have ht := ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2) (y : ℂ) (2 * μ)
  push_cast at ht
  unfold reducedWhittaker scaledTricomi whittakerCoeff coulombUnit
  rw [ht, hc, neg_neg, show -2 * -μ = 2 * μ by ring, show 1 / 2 + -μ = 1 / 2 - μ by ring,
    show 1 + 2 * -μ = 1 - 2 * μ by ring, mul_sub]
  nth_rw 1 [← hp]
  rw [hs, div_neg, ← hm]
  ring

private theorem two_pow (s : ℂ) : (2 : ℂ) ^ s ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (by norm_num))

private theorem ratio_eq (μ κ : ℂ) :
    whittakerRatio μ κ = 2 ^ (2 * μ) * Gamma (-2 * μ) * Gamma (argW μ κ) /
      (Gamma (2 * μ) * Gamma (argW (-μ) κ)) := by
  unfold whittakerRatio whittakerCoeff
  rw [neg_neg, show -2 * -μ = 2 * μ by ring,
    show (2 : ℂ) ^ (1 / 2 + μ) = 2 ^ (1 / 2 + -μ) * 2 ^ (2 * μ) by
      rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      ring_nf]
  simp only [div_eq_mul_inv, mul_inv_rev]
  have h := two_pow (whittakerShift κ)
  have k := two_pow (1 / 2 + -μ)
  field_simp

private theorem at_neutral {μ : ℂ} (hμ : 0 < μ.re)
    (hb : Gamma (1 / 2 - μ) ≠ 0) :
    whittakerRatio μ 0 = 2 ^ (-2 * μ) * Gamma (-μ) / Gamma μ := by
  have h := Gamma_mul_Gamma_add_half μ
  have k := Gamma_mul_Gamma_add_half (-μ)
  rw [show -μ + 1 / 2 = 1 / 2 - μ by ring, show 2 * -μ = -2 * μ by ring] at k
  rw [add_comm μ] at h
  rw [ratio_eq]
  simp only [argW, whittakerShift, mul_zero, add_zero, ← sub_eq_add_neg]
  have hd : Gamma (2 * μ) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [two_mul, add_re]; linarith)
  have hm := Gamma_ne_zero_of_re_pos hμ
  rw [div_eq_div_iff (mul_ne_zero hd hb) hm]
  calc
    _ = 2 ^ (2 * μ) * Gamma (-2 * μ) * (Gamma μ * Gamma (1 / 2 + μ)) := by ring
    _ = 2 ^ (-2 * μ) * Gamma (2 * μ) * (Gamma (-μ) * Gamma (1 / 2 - μ)) := by
      rw [h, k]
      have e : (2 : ℂ) ^ (2 * μ) * 2 ^ (1 - 2 * μ) =
          2 ^ (-2 * μ) * 2 ^ (1 - -2 * μ) := by
        rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
          ← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
        ring_nf
      linear_combination Gamma (-2 * μ) * Gamma (2 * μ) * (Real.sqrt Real.pi : ℂ) * e
    _ = _ := by ring

private theorem gamma_slope {μ : ℂ} (h : ∀ m : ℕ, 1 / 2 + μ ≠ -(m : ℂ)) :
    HasDerivAt (fun κ => Gamma (argW μ κ))
      (digamma (1 / 2 + μ) * Gamma (1 / 2 + μ) * (2 / 3)) 0 := by
  have ha : HasDerivAt (argW μ) (2 / 3) 0 := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' (0 : ℂ)).const_mul (2 / 3 : ℂ)).const_add (1 / 2 + μ))
  have h0 : argW μ 0 = 1 / 2 + μ := by simp [argW, whittakerShift]
  rw [digamma_def, logDeriv, Pi.div_apply, div_mul_cancel₀ _ (Gamma_ne_zero h), ← h0]
  exact ((differentiableAt_Gamma _ (h0.symm ▸ h)).hasDerivAt.comp 0 ha)

private theorem slope {μ : ℂ} (hp : 0 < μ.re) (h : ∀ n : ℤ, 1 / 2 - μ ≠ n) :
    HasDerivAt (whittakerRatio μ)
      (whittakerRatio μ 0 * (2 / 3 * Real.pi * tan (Real.pi * μ))) 0 := by
  have ha : ∀ m : ℕ, 1 / 2 + μ ≠ -(m : ℂ) := by
    intro m he
    have := congrArg Complex.re he
    simp only [add_re, div_ofNat_re, one_re, neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb := regular h
  have hd : Gamma (2 * μ) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [two_mul, add_re]; linarith)
  have h0 : Gamma (argW (-μ) 0) ≠ 0 := by
    simpa [argW, whittakerShift, sub_eq_add_neg] using Gamma_ne_zero hb
  have hr := digamma_one_sub h
  rw [show 1 - (1 / 2 - μ) = 1 / 2 + μ by ring,
    show (Real.pi : ℂ) * (1 / 2 - μ) = Real.pi / 2 - Real.pi * μ by ring,
    cot, cos_sub, sin_sub, sin_pi_div_two, cos_pi_div_two] at hr
  simp only [zero_mul, one_mul, zero_add, sub_zero] at hr
  have hk := ((gamma_slope ha).const_mul ((2 : ℂ) ^ (2 * μ) * Gamma (-2 * μ))).div
    ((gamma_slope (μ := -μ) (by simpa [sub_eq_add_neg] using hb)).const_mul
      (Gamma (2 * μ))) (mul_ne_zero hd h0)
  rw [funext (ratio_eq μ)]
  convert hk using 1
  simp only [argW, whittakerShift, mul_zero, add_zero, ← sub_eq_add_neg, hr, tan]
  have hn := Gamma_ne_zero hb
  field_simp [hd, hn]
  ring

/-- Equality on a punctured right neighborhood determines the two coefficients. -/
def RepresentsW (μ κ lower upper : ℂ) : Prop :=
  ∀ᶠ y : ℝ in 𝓝[>] 0, reducedWhittaker μ κ y =
    lower * coulombUnit (-μ) κ y + upper * (y : ℂ) ^ (2 * μ) * coulombUnit μ κ y

private theorem unique_pair {μ κ : ℂ} (hp : 0 < μ.re)
    (hm : Gamma (1 + 2 * -μ) ≠ 0) (ha : Gamma (1 + 2 * μ) ≠ 0)
    {l u : ℂ} (rep : RepresentsW μ κ l u) :
    l = whittakerCoeff (-μ) κ ∧ u = whittakerCoeff μ κ := by
  obtain ⟨cm, vm⟩ := coulombUnit_at_zero (κ := κ) hm
  obtain ⟨ca, va⟩ := coulombUnit_at_zero (κ := κ) ha
  have hx : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have tm := cm.tendsto.comp hx
  have ta := ca.tendsto.comp hx
  rw [vm] at tm
  rw [va] at ta
  have ht : Tendsto (fun y : ℝ => (y : ℂ) ^ (2 * μ)) (𝓝[>] 0) (𝓝 0) := by
    have hh : 0 < (2 * μ).re := by rw [two_mul, add_re]; linarith
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc := (Real.continuousAt_rpow_const (x := 0) (q := (2 * μ).re) (Or.inr hh.le)).tendsto
    rw [Real.zero_rpow hh.ne'] at hc
    apply (hc.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (norm_cpow_eq_rpow_re_of_pos hy _).symm
  have diff : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (l - whittakerCoeff (-μ) κ) * coulombUnit (-μ) κ y =
      (whittakerCoeff μ κ - u) * (y : ℂ) ^ (2 * μ) * coulombUnit μ κ y := by
    filter_upwards [rep, self_mem_nhdsWithin] with y hy hy0
    rw [whittaker_connection μ κ y (le_of_lt hy0)] at hy
    linear_combination -hy
  have hl := tendsto_nhds_unique_of_eventuallyEq (tm.const_mul (l - whittakerCoeff (-μ) κ))
    ((ht.const_mul (whittakerCoeff μ κ - u)).mul ta) diff
  simp only [mul_one, mul_zero, sub_eq_zero] at hl
  have pos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  obtain ⟨y, he, hy, hn⟩ := (diff.and (pos.and (ta.eventually_ne one_ne_zero))).exists
  have hpow : (y : ℂ) ^ (2 * μ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (ne_of_gt hy)))
  rw [hl, sub_self, zero_mul] at he
  have heq := (mul_eq_zero.mp he.symm).resolve_right hn
  exact ⟨hl, (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hpow)).symm⟩

/-- The neutral strip excludes every gamma pole. The ratio comes from
the unique pair of unit columns on the positive ray. -/
theorem whittaker_identification {μ : ℂ} (lo : 4.90 ≤ 2 * μ.re) (hi : 2 * μ.re ≤ 4.91) :
    (∀ ν κ y : ℂ, HasSum (fun n : ℕ => exp (-y) * Gamma (1 + 2 * ν) *
      ((2 * y) ^ n * (Polynomial.eval (1 / 2 + ν + 2 / 3 * κ) (ascPochhammer ℂ n) /
        (n.factorial * Gamma (1 + 2 * ν + n))))) (coulombUnit ν κ y)) ∧
    (∀ κ : ℂ, ∀ y : ℝ, 0 < y → (y : ℂ) ^ (1 / 2 - μ) * reducedWhittaker μ κ y =
      (2 : ℂ) ^ whittakerShift κ * coulombW μ κ (2 * y)) ∧
    (∀ κ : ℂ, ‖κ‖ < 0.03 →
      (∀ l u : ℂ, RepresentsW μ κ l u ↔
        l = whittakerCoeff (-μ) κ ∧ u = whittakerCoeff μ κ) ∧
      whittakerCoeff (-μ) κ ≠ 0 ∧ whittakerCoeff μ κ ≠ 0 ∧
      whittakerRatio μ κ = 2 ^ (2 * μ) * Gamma (-2 * μ) * Gamma (argW μ κ) /
        (Gamma (2 * μ) * Gamma (argW (-μ) κ))) ∧
    whittakerRatio μ 0 = 2 ^ (-2 * μ) * Gamma (-μ) / Gamma μ ∧
    HasDerivAt (whittakerRatio μ)
      (whittakerRatio μ 0 * (2 / 3 * Real.pi * tan (Real.pi * μ))) 0 := by
  have hp : 0 < μ.re := by linarith
  have hs : ∀ n : ℤ, 1 / 2 - μ ≠ n :=
    strip (j := -2) (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨coulomb_series, fun κ _ hy => whittaker_scale μ κ hy, ?_,
    at_neutral hp (Gamma_ne_zero (regular hs)), slope hp hs⟩
  intro κ hk
  have hr := abs_lt.mp ((abs_re_le_norm κ).trans_lt hk)
  have hm : Gamma (1 + 2 * -μ) ≠ 0 :=
    Gamma_ne_zero (regular (strip (j := -4) (by norm_num; linarith) (by norm_num; linarith)))
  have ha : Gamma (1 + 2 * μ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num; linarith)
  have hd : Gamma (-2 * μ) ≠ 0 :=
    Gamma_ne_zero (regular (strip (j := -5) (by norm_num; linarith) (by norm_num; linarith)))
  have hb : Gamma (argW (-μ) κ) ≠ 0 := by
    apply Gamma_ne_zero
    apply regular
    apply strip (j := -2) <;> norm_num [argW, whittakerShift] <;> linarith
  have hc : Gamma (argW μ κ) ≠ 0 := by
    apply Gamma_ne_zero_of_re_pos
    norm_num [argW, whittakerShift]
    linarith
  refine ⟨fun l u => ⟨unique_pair hp hm ha, ?_⟩, ?_, ?_, ratio_eq μ κ⟩
  · rintro ⟨rfl, rfl⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact whittaker_connection μ κ y (le_of_lt hy)
  · unfold whittakerCoeff
    rw [neg_neg, show -2 * -μ = 2 * μ by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (two_pow _) (two_pow _))
      (Gamma_ne_zero_of_re_pos (by norm_num; linarith))) hc
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (two_pow _) (two_pow _)) hd) hb

end
end GororobaMath.Cataldo
