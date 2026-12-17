/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoEnds
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
open Filter Topology Complex Set

namespace GororobaMath.Cataldo
noncomputable section

theorem tendsto_regSeries_zero {a : ℕ → ℝ} {K : ℝ} (ha0 : a 0 = 1)
    (ha : ∀ n, |a n| * (3 / 4 : ℝ) ^ n ≤ K) :
    Tendsto (regSeries a) (𝓝[>] 0) (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have z : Tendsto (fun x : ℝ => 4 * K * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
      |>.const_mul (4 * K)
  refine squeeze_zero_norm' ?_ z
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have htpos := ht.1
  have ht34 : t < 3 / 4 := by linarith [ht.2]
  have hs := summable_reg ha ht.1 ht34
  have hsub : regSeries a t - 1 = ∑' n : ℕ, a (n + 1) * t ^ (n + 1) := by
    unfold regSeries
    rw [hs.tsum_eq_zero_add, ha0, pow_zero, mul_one, add_sub_cancel_left]
  rw [hsub]
  have hsum : Summable fun n : ℕ => (4 / 3 * K * t) * (2 / 3 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc
    ‖∑' n : ℕ, a (n + 1) * t ^ (n + 1)‖
        ≤ ∑' n : ℕ, ‖a (n + 1) * t ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm (hs.comp_injective Nat.succ_injective).norm
    _ ≤ ∑' n : ℕ, (4 / 3 * K * t) * (2 / 3 : ℝ) ^ n := by
          refine Summable.tsum_le_tsum (fun n => ?_)
            (hs.comp_injective Nat.succ_injective).norm hsum
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht.1, pow_succ']
          have hpow : t ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ ht.1.le ht.2.le n
          have h1 : |a (n + 1)| * (t * t ^ n) ≤ |a (n + 1)| * (t * (1 / 2 : ℝ) ^ n) := by gcongr
          have h2 : (1 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ (n + 1) * (4 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := by
            rw [pow_succ, mul_assoc ((3 / 4 : ℝ) ^ n), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num,
              mul_one, ← mul_pow]; norm_num
          calc
            |a (n + 1)| * (t * t ^ n) ≤ |a (n + 1)| * (t * (1 / 2 : ℝ) ^ n) := h1
            _ = (|a (n + 1)| * (3 / 4 : ℝ) ^ (n + 1)) * (4 / 3 * t * (2 / 3 : ℝ) ^ n) := by
                rw [h2]; ring
            _ ≤ K * (4 / 3 * t * (2 / 3 : ℝ) ^ n) := by
                exact mul_le_mul_of_nonneg_right (ha (n + 1)) (by positivity)
            _ = (4 / 3 * K * t) * (2 / 3 : ℝ) ^ n := by ring
    _ = 4 * K * t := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring

theorem tendsto_regMoment_zero {a : ℕ → ℝ} {K : ℝ}
    (ha : ∀ n, |a n| * (3 / 4 : ℝ) ^ n ≤ K) :
    Tendsto (regMoment a) (𝓝[>] 0) (𝓝 0) := by
  have hg1 : Summable fun n : ℕ => (n : ℝ) * (2 / 3 : ℝ) ^ n := by
    simpa only [pow_one] using
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)
  have hg0 : Summable fun n : ℕ => (2 / 3 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ n := by
    refine (hg1.add hg0).congr fun n => ?_
    push_cast; ring
  let S : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ n
  have z : Tendsto (fun x : ℝ => 4 / 3 * K * S * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
      |>.const_mul (4 / 3 * K * S)
  refine squeeze_zero_norm' ?_ z
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have htpos := ht.1
  have ht34 : t < 3 / 4 := by linarith [ht.2]
  have hs : Summable fun n : ℕ => (n : ℝ) * a n * t ^ n := by
    simpa only [pow_one] using summable_moment ha 1 ht.1.le ht34
  have hmom : regMoment a t = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a (n + 1) * t ^ (n + 1) := by
    unfold regMoment
    rw [hs.tsum_eq_zero_add]
    simp
  rw [hmom]
  have hsum : Summable fun n : ℕ => (4 / 3 * K * t) * (((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ n) :=
    hg.mul_left _
  calc
    ‖∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a (n + 1) * t ^ (n + 1)‖
        ≤ ∑' n : ℕ, ‖((n + 1 : ℕ) : ℝ) * a (n + 1) * t ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm (hs.comp_injective Nat.succ_injective).norm
    _ ≤ ∑' n : ℕ, (4 / 3 * K * t) * (((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ n) := by
          refine Summable.tsum_le_tsum (fun n => ?_)
            (hs.comp_injective Nat.succ_injective).norm hsum
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos ht.1, pow_succ']
          have hpow : t ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ ht.1.le ht.2.le n
          have h1 : ((n + 1 : ℕ) : ℝ) * |a (n + 1)| * (t * t ^ n) ≤
              ((n + 1 : ℕ) : ℝ) * |a (n + 1)| * (t * (1 / 2 : ℝ) ^ n) := by gcongr
          have h2 : (1 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ (n + 1) * (4 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := by
            rw [pow_succ, mul_assoc ((3 / 4 : ℝ) ^ n), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num,
              mul_one, ← mul_pow]; norm_num
          calc
            ((n + 1 : ℕ) : ℝ) * |a (n + 1)| * (t * t ^ n)
                ≤ ((n + 1 : ℕ) : ℝ) * |a (n + 1)| * (t * (1 / 2 : ℝ) ^ n) := h1
            _ = (|a (n + 1)| * (3 / 4 : ℝ) ^ (n + 1)) *
                  (4 / 3 * t * (((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ n)) := by
                rw [h2]; ring
            _ ≤ K * (4 / 3 * t * (((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ n)) := by
                exact mul_le_mul_of_nonneg_right (ha (n + 1)) (by positivity)
            _ = (4 / 3 * K * t) * (((n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ n) := by ring
    _ = 4 / 3 * K * S * t := by
          rw [tsum_mul_left]
          ring

theorem farCoeffs_bound {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi)
    (hrec : CompactRecurrence (tailIndex C) (rightP C) (farCoeffs C)) :
    ∃ K : ℝ, ∀ n : ℕ, |farCoeffs C n| * (3 / 4 : ℝ) ^ n ≤ K := by
  exact exists_majorant_on_window (by linarith [tail_index_gt C])
    (fun k => (compact_coefficients hc k).2) hrec

theorem tendsto_one_sub_compactU :
    Tendsto (fun x : ℝ => 1 - compactU x) atTop (𝓝[>] 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hne : 1 + x ≠ 0 := by linarith
  unfold compactU
  field_simp [hne]
  ring

theorem far_tail_decay {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi)
    (hrec : CompactRecurrence (tailIndex C) (rightP C) (farCoeffs C)) :
    Tendsto (liftValue (farValue C)) atTop (𝓝 0) ∧
    Tendsto (liftSlope (farValue C) (farSlope C)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := farCoeffs_bound hc hrec
  have hs2 : 2 < tailIndex C := tail_index_gt C
  have hreg : Tendsto (regSeries (farCoeffs C)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_regSeries_zero hrec.1 hK
  have hmom : Tendsto (regMoment (farCoeffs C)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_regMoment_zero hK
  have hpow1 : Tendsto (fun t : ℝ => t ^ (tailIndex C - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (tailIndex C - 1) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpow0 : Tendsto (fun t : ℝ => t ^ tailIndex C) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (tailIndex C) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h
    exact h.mono_left nhdsWithin_le_nhds
  constructor
  · have hreal : Tendsto (fun t : ℝ => t ^ (tailIndex C - 1) * regSeries (farCoeffs C) t)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hpow1.mul hreg
    have hcomp : Tendsto
        (fun x : ℝ => (((1 - compactU x) ^ (tailIndex C - 1) *
          regSeries (farCoeffs C) (1 - compactU x) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hreal.comp tendsto_one_sub_compactU))
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have ht : 1 - compactU x = (1 + x)⁻¹ := by unfold compactU; field_simp [h1x]; ring
    have htpos : 0 < 1 - compactU x := by rw [ht]; positivity
    unfold liftValue farValue frobValue
    norm_cast
    rw [Real.rpow_sub_one htpos.ne', ht, div_inv_eq_mul]
    ring
  · have hreal : Tendsto
        (fun t : ℝ => t ^ tailIndex C *
          ((1 - tailIndex C) * regSeries (farCoeffs C) t - regMoment (farCoeffs C) t))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hpow0.mul ((hreg.const_mul (1 - tailIndex C)).sub hmom)
    have hcomp : Tendsto
        (fun x : ℝ => (((1 - compactU x) ^ tailIndex C *
          ((1 - tailIndex C) * regSeries (farCoeffs C) (1 - compactU x) -
            regMoment (farCoeffs C) (1 - compactU x)) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hreal.comp tendsto_one_sub_compactU))
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have ht : 1 - compactU x = (1 + x)⁻¹ := by unfold compactU; field_simp [h1x]; ring
    have htpos : 0 < 1 - compactU x := by rw [ht]; positivity
    unfold liftSlope farValue farSlope frobValue frobSlope
    norm_cast
    rw [Real.rpow_sub_one htpos.ne', ht, div_inv_eq_mul]
    field_simp
    ring

theorem far_midpoint_ne_zero {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi)
    (hrec : CompactRecurrence (tailIndex C) (rightP C) (farCoeffs C))
    (hcont : ContinuousOn (fun u : ℝ => compactPotential C u) (Ico (1 / 2 : ℝ) 1)) :
    (farValue C (1 / 2), farSlope C (1 / 2)) ≠ (0, 0) := by
  intro h0
  obtain ⟨K, hK⟩ := farCoeffs_bound hc hrec
  have hzero_on : ∀ u ∈ Ico (1 / 2 : ℝ) 1, farValue C u = 0 := by
    intro u hu
    let b : ℝ := (u + 1) / 2
    have hb1 : b < 1 := by unfold b; linarith [hu.2]
    have hub : u ≤ b := by unfold b; linarith [hu.2]
    have hsub : Icc (1 / 2 : ℝ) b ⊆ Ico (1 / 2 : ℝ) 1 := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hb1⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hsub)
    let L : ℝ := max 1 M
    let f : ℝ → ℂ × ℂ := fun x => (farValue C x, farSlope C x)
    let f' : ℝ → ℂ × ℂ := fun x => (farSlope C x, compactPotential C x * farValue C x)
    have hderiv : ∀ x ∈ Icc (1 / 2 : ℝ) b, HasDerivAt f (f' x) x := fun x hx =>
      (far_compact_equation hc (hsub hx)).1.prodMk (far_compact_equation hc (hsub hx)).2
    have hle := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := L) (ε := 0)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by change ‖(farValue C (1/2), farSlope C (1/2))‖ ≤ 0; rw [h0]; simp)
      (fun x hx => by
        have hx' : x ∈ Icc (1 / 2 : ℝ) b := Ico_subset_Icc_self hx
        simp only [add_zero, Prod.norm_def, f', f, norm_mul]
        refine max_le ?_ ?_
        · calc
            ‖farSlope C x‖ ≤ 1 * max ‖farValue C x‖ ‖farSlope C x‖ := by
              rw [one_mul]; exact le_max_right _ _
            _ ≤ L * max ‖farValue C x‖ ‖farSlope C x‖ := by
              exact mul_le_mul_of_nonneg_right (le_max_left 1 M) (by positivity)
        · calc
            ‖compactPotential C x‖ * ‖farValue C x‖
                ≤ M * max ‖farValue C x‖ ‖farSlope C x‖ :=
                  mul_le_mul (hM x hx') (le_max_left _ _) (norm_nonneg _)
                    (le_trans (norm_nonneg _) (hM x hx'))
            _ ≤ L * max ‖farValue C x‖ ‖farSlope C x‖ := by
                  exact mul_le_mul_of_nonneg_right (le_max_right 1 M) (by positivity))
      u ⟨hu.1, hub⟩
    simp only [gronwallBound, zero_mul, zero_div, zero_add, ite_self] at hle
    exact congrArg Prod.fst (norm_le_zero_iff.mp hle)
  have hreg0 : Tendsto (regSeries (farCoeffs C)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hu : 1 - t ∈ Ico (1 / 2 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv := hzero_on (1 - t) hu
    unfold farValue frobValue at hv
    have hv' : t ^ tailIndex C * regSeries (farCoeffs C) t = 0 := by
      simpa [sub_sub_cancel] using congrArg Complex.re hv
    exact (mul_eq_zero.mp hv').resolve_left (Real.rpow_pos_of_pos ht.1 _).ne' |>.symm
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hreg0 (tendsto_regSeries_zero hrec.1 hK)
  norm_num at h01

end
end GororobaMath.Cataldo
