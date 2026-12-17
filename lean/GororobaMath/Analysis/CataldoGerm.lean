/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoDecay
public import GororobaMath.Analysis.CataldoEndpoint

/-!
# Analytic throat germ and neutral threshold solution

The normalized throat factor `(1 + z)^(5/4) * regSeriesC (nearCoeffs C) (z / (1 + z))`
is analytic at `0` with value `1`. Multiplying by `z^(-1/4)` yields the singular
throat mode matching `liftValue (nearValue C)` and `liftSlope (nearValue C) (nearSlope C)`
on positive reals near `0`, assembling `CompactEnds` and `NeutralSolution`.
-/

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
noncomputable section

def regSeriesC (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) * z ^ n

def compactFactor (C : ℝ) (z : ℂ) : ℂ :=
  (1 + z) ^ (5 / 4 : ℂ) * regSeriesC (nearCoeffs C) (z / (1 + z))

def compactMode (C : ℝ) (z : ℂ) : ℂ :=
  z ^ (-1 / 4 : ℂ) * compactFactor C z

theorem compactFactor_zero (C : ℝ) : compactFactor C 0 = 1 := by
  unfold compactFactor regSeriesC
  simp only [add_zero, zero_div, one_cpow, one_mul]
  rw [tsum_eq_single 0]
  · simp [nearCoeffs, (compact_recurrence (Or.inl rfl) (leftP C)).1]
  · intro n hn
    simp [zero_pow hn]

theorem regSeriesC_hasFPowerSeriesAt {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi) :
    HasFPowerSeriesAt (regSeriesC (nearCoeffs C))
      (FormalMultilinearSeries.ofScalars ℂ fun n => (nearCoeffs C n : ℂ)) 0 := by
  obtain ⟨K, hK⟩ := exists_majorant_on_window (le_refl (-1 / 4))
    (fun k => (compact_coefficients hc k).1) (compact_recurrence (Or.inl rfl) (leftP C))
  have habs : Summable (fun n : ℕ => |nearCoeffs C n| * (1 / 2 : ℝ) ^ n) :=
    summable_reg (a := fun n => |nearCoeffs C n|) (K := K) (t := 1 / 2)
      (fun n => by simpa [abs_abs, nearCoeffs] using hK n) (by norm_num) (by norm_num)
  refine ⟨((1 / 2 : NNReal) : ENNReal), ?_, by positivity, ?_⟩
  · exact
      (FormalMultilinearSeries.ofScalars ℂ fun n => (nearCoeffs C n : ℂ)).le_radius_of_summable_norm
      (r := (1 / 2 : NNReal)) (by
        simpa [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]
          using habs)
  · intro y hy
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
    have hy' : ‖y‖ ≤ 1 / 2 := by
      have hlt : ENNReal.ofReal ‖y‖ < ENNReal.ofReal (1 / 2) := by simpa using hy
      exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlt).le
    have hsum : Summable (fun n : ℕ => (nearCoeffs C n : ℂ) * y ^ n) := by
      refine habs.of_norm_bounded fun n => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy' n) (abs_nonneg _)
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, regSeriesC]
      using hsum.hasSum

theorem compact_factor_analytic {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi) :
    AnalyticAt ℂ (compactFactor C) 0 := by
  have hreg : AnalyticAt ℂ (regSeriesC (nearCoeffs C)) 0 :=
    (regSeriesC_hasFPowerSeriesAt hc).analyticAt
  have h1 : AnalyticAt ℂ (fun z : ℂ => 1 + z) 0 := analyticAt_const.add analyticAt_id
  have hpow : AnalyticAt ℂ (fun z : ℂ => (1 + z) ^ (5 / 4 : ℂ)) 0 :=
    by
      have hd : DifferentiableOn ℂ (fun z : ℂ => (1 + z) ^ (5 / 4 : ℂ))
          {z | 1 + z ∈ slitPlane} := fun z hz =>
        (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).cpow
          (differentiableAt_const (5 / 4 : ℂ)) hz).differentiableWithinAt
      exact hd.analyticAt ((isOpen_slitPlane.preimage
        (continuous_const.add continuous_id)).mem_nhds (by simp))
  have hdiv : AnalyticAt ℂ (fun z : ℂ => z / (1 + z)) 0 :=
    analyticAt_id.div h1 (by norm_num)
  have hcomp : AnalyticAt ℂ (fun z : ℂ => regSeriesC (nearCoeffs C) (z / (1 + z))) 0 :=
    by
      exact AnalyticAt.comp (f := fun z : ℂ => z / (1 + z))
        (g := regSeriesC (nearCoeffs C)) (by simpa using hreg) hdiv
  exact hpow.mul hcomp

private theorem throat_eq_pos (C : ℝ) {x : ℝ} (hx : 0 < x) :
    liftValue (nearValue C) x = compactMode C x := by
  have hx1 : 0 < 1 + x := by linarith
  have hpow_real :
      (1 + x) * (compactU x) ^ (-1 / 4 : ℝ) = x ^ (-1 / 4 : ℝ) * (1 + x) ^ (5 / 4 : ℝ) := by
    unfold compactU
    rw [Real.div_rpow hx.le hx1.le]
    have h1 : (1 + x) / (1 + x) ^ (-1 / 4 : ℝ) = (1 + x) ^ (5 / 4 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (1 + x)]
      rw [← Real.rpow_sub hx1]
      norm_num
    calc
      (1 + x) * (x ^ (-1 / 4 : ℝ) / (1 + x) ^ (-1 / 4 : ℝ))
          = x ^ (-1 / 4 : ℝ) * ((1 + x) / (1 + x) ^ (-1 / 4 : ℝ)) := by ring
      _ = x ^ (-1 / 4 : ℝ) * (1 + x) ^ (5 / 4 : ℝ) := by rw [h1]
  have hpow_c :
      (1 + (x : ℂ)) * (((compactU x) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) =
        (x : ℂ) ^ (-1 / 4 : ℂ) * (1 + (x : ℂ)) ^ (5 / 4 : ℂ) := by
    have hcast : (((1 + x) * (compactU x) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) =
        ((x ^ (-1 / 4 : ℝ) * (1 + x) ^ (5 / 4 : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast hpow_real
    rw [ofReal_mul, ofReal_add, ofReal_one, ofReal_mul,
      Complex.ofReal_cpow hx.le, Complex.ofReal_cpow hx1.le] at hcast
    simpa only [ofReal_add, ofReal_one, ofReal_div, ofReal_neg, ofReal_ofNat] using hcast
  have hser :
      (regSeries (nearCoeffs C) (compactU x) : ℂ) =
        regSeriesC (nearCoeffs C) ((x : ℂ) / (1 + (x : ℂ))) := by
    unfold regSeries regSeriesC compactU
    simp only [ofReal_tsum, ofReal_mul, ofReal_pow, ofReal_div, ofReal_add, ofReal_one]
  unfold liftValue nearValue frobValue compactMode compactFactor
  rw [ofReal_mul, ← mul_assoc, hpow_c, hser, mul_assoc]

theorem throat_match {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi) :
    ∀ᶠ x : ℝ in 𝓝[>] 0,
      liftValue (nearValue C) x = compactMode C x ∧
      liftSlope (nearValue C) (nearSlope C) x = deriv (compactMode C) x := by
  have han : ∀ᶠ x : ℝ in 𝓝[>] 0, AnalyticAt ℂ (compactFactor C) (x : ℂ) := by
    have h0 : ∀ᶠ z : ℂ in 𝓝 0, AnalyticAt ℂ (compactFactor C) z :=
      (compact_factor_analytic hc).eventually_analyticAt
    have hreal : ∀ᶠ x : ℝ in 𝓝 0, AnalyticAt ℂ (compactFactor C) (x : ℂ) :=
      (by simpa only [ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto :
        Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0)).eventually h0
    exact mem_nhdsWithin_of_mem_nhds hreal
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1), han] with x h hax
  have hx := h.1
  have hx1 := h.2
  refine ⟨throat_eq_pos C hx, ?_⟩
  have hu : compactU x ∈ Ioc (0 : ℝ) (1 / 2) := by
    unfold compactU
    exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 1 + x)).2 (by linarith)⟩
  have hlift := (compact_lift hx (near_compact_equation hc hu).1
    (near_compact_equation hc hu).2).1
  have heq : (fun y : ℝ => compactMode C y) =ᶠ[𝓝 x] liftValue (nearValue C) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx hx1) fun y hy => (throat_eq_pos C hy.1).symm
  have hreal_deriv :
      HasDerivAt (fun y : ℝ => compactMode C y) (liftSlope (nearValue C) (nearSlope C) x) x :=
    hlift.congr_of_eventuallyEq heq
  have hdiff : DifferentiableAt ℂ (compactMode C) (x : ℂ) :=
    (differentiableAt_id.cpow (differentiableAt_const (-1 / 4 : ℂ))
      (ofReal_mem_slitPlane.mpr hx)).mul hax.differentiableAt
  have hcomplex_deriv :
      HasDerivAt (fun y : ℝ => compactMode C y) (deriv (compactMode C) x) x :=
    hdiff.hasDerivAt.comp_ofReal
  exact hreal_deriv.unique hcomplex_deriv

private theorem compactPotential_continuousOn (C : ℂ) :
    ContinuousOn (fun u : ℝ => compactPotential C u) (Ico (1 / 2 : ℝ) 1) := by
  unfold compactPotential exteriorNumerator
  have hne : ∀ u ∈ Ico (1 / 2 : ℝ) 1,
      576 * (u : ℂ) ^ 2 * (1 - (u : ℂ)) ^ 2 * (4 - (u : ℂ)) ^ 2 ≠ 0 := by
    intro u hu
    have h1 : (u : ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by linarith [hu.1])
    have h2 : 1 - (u : ℂ) ≠ 0 := by exact_mod_cast (show 1 - u ≠ 0 by linarith [hu.2])
    have h3 : 4 - (u : ℂ) ≠ 0 := by exact_mod_cast (show 4 - u ≠ 0 by linarith [hu.2])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1))
      (pow_ne_zero 2 h2)) (pow_ne_zero 2 h3)
  fun_prop (disch := exact hne)

theorem compact_ends {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi) :
    CompactEnds C (compactMode C) (nearValue C) (nearSlope C) (farValue C) (farSlope C) := by
  have hrec := compact_recurrence (Or.inr (tail_index_gt C)) (rightP C)
  have hdecay := far_tail_decay hc hrec
  exact ⟨fun _ hu => near_compact_equation hc hu,
    fun _ hu => far_compact_equation hc hu,
    far_midpoint_ne_zero hc hrec (compactPotential_continuousOn C),
    throat_match hc, hdecay.1, hdecay.2⟩

theorem neutral_solution_exists :
    ∃ C ∈ Ioo thresholdLo thresholdHi, NeutralSolution C (compactMode C) := by
  exact threshold_from_jets (fun _ hc => compact_ends hc) (fun C _ => midpoint_jets C)
    compact_tests.1 compact_tests.2

end
end GororobaMath.Cataldo
