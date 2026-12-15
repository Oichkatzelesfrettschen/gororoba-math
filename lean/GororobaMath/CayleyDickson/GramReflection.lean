/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

/-! # Reflection and transfer at a strict spectral cutoff -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Module
open scoped Topology
namespace GramLimit.Reflection

variable {E F : Type * } [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Minimum codimension needed to restrict the operator norm to at most t. -/
def excess (t : ℝ) (A : E →ₗ[ℝ] F) : ℕ :=
  sInf {n | ∃ U : Submodule ℝ E, n = finrank ℝ E - finrank ℝ U ∧
    ∀ x ∈ U, ‖A x‖ ≤ t * ‖x‖}

omit [FiniteDimensional ℝ E] in
theorem attain (t : ℝ) (A : E →ₗ[ℝ] F) :
    ∃ U : Submodule ℝ E, excess t A = finrank ℝ E - finrank ℝ U ∧
      ∀ x ∈ U, ‖A x‖ ≤ t * ‖x‖ := by
  unfold excess
  exact Nat.sInf_mem (s := {n | ∃ U : Submodule ℝ E,
    n = finrank ℝ E - finrank ℝ U ∧ ∀ x ∈ U, ‖A x‖ ≤ t * ‖x‖})
    ⟨_, ⊥, rfl, by simp⟩

/-- A split into complementary low and high right singular subspaces
identifies the minimum codimension with the strict count, even at ties. -/
theorem count_of_split (t : ℝ) (A : E →ₗ[ℝ] F) (U V : Submodule ℝ E)
    (dim : finrank ℝ U + finrank ℝ V = finrank ℝ E)
    (lo : ∀ x ∈ U, ‖A x‖ ≤ t * ‖x‖)
    (hi : ∀ x ∈ V, x ≠ 0 → t * ‖x‖ < ‖A x‖) :
    excess t A = finrank ℝ V := by
  have h : excess t A ≤ finrank ℝ E - finrank ℝ U :=
    Nat.sInf_le (s := {n | ∃ W : Submodule ℝ E, n = finrank ℝ E - finrank ℝ W ∧
      ∀ x ∈ W, ‖A x‖ ≤ t * ‖x‖}) ⟨_, rfl, lo⟩
  obtain ⟨W, hw, w⟩ := attain t A
  have hd : Disjoint W V := by
    rw [Submodule.disjoint_def]
    exact fun x hx hy => Classical.byContradiction fun h0 => (hi x hy h0).not_ge (w x hx)
  have := Submodule.finrank_add_finrank_le_of_disjoint hd
  omega

theorem reflected (t : ℝ) (A B : E →ₗ[ℝ] F) :
    excess t A ≤ excess t (A + B) + excess t (A - B) := by
  obtain ⟨U, hu, u⟩ := attain t (A + B)
  obtain ⟨V, hv, v⟩ := attain t (A - B)
  have low : ∀ x ∈ U ⊓ V, ‖A x‖ ≤ t * ‖x‖ := by
    intro x hx
    have e : (A + B) x + (A - B) x = (2 : ℝ) • A x := by
      simp only [LinearMap.add_apply, LinearMap.sub_apply]
      module
    have h := norm_add_le ((A + B) x) ((A - B) x)
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith [u x hx.1, v x hx.2]
  have h : excess t A ≤ finrank ℝ E - finrank ℝ (U ⊓ V : Submodule ℝ E) :=
    Nat.sInf_le (s := {n | ∃ W : Submodule ℝ E, n = finrank ℝ E - finrank ℝ W ∧
      ∀ x ∈ W, ‖A x‖ ≤ t * ‖x‖}) ⟨_, rfl, low⟩
  have := U.finrank_sup_add_finrank_inf_eq V
  have := (U ⊔ V : Submodule ℝ E).finrank_le
  omega

/-- The fixed quaternion block contributes two singular values and reflection costs a half. -/
def lower (x : ℝ) := Real.exp (-4 * x) * (1 + 4 * x + 8 * x ^ 2) / 4

theorem strict_limit {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (conv : Tendsto ν atTop (𝓝 μ)) {x : ℝ}
    (bound : ∀ b > x, ∀ᶠ n in atTop, lower b ≤ (ν n : Measure ℝ).real (Ioi b)) :
    lower x ≤ (μ : Measure ℝ).real (Ioi x) := by
  have hc : Continuous lower := by unfold lower; fun_prop
  refine le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ioi x) (hc.tendsto x)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto conv
    (isClosed_Ici (a := b))
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  refine le_trans ?_ (h.trans (measure_mono (Ici_subset_Ioi.mpr hb)))
  refine le_limsup_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [bound b hb] with n hn
  exact ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hn).trans
    (measure_mono Ioi_subset_Ici_self)

theorem positive (x : ℝ) (hx : 0 ≤ x) : 0 < lower x := by
  unfold lower
  positivity

theorem unbounded {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (conv : Tendsto ν atTop (𝓝 μ))
    (bound : ∀ b > 0, ∀ᶠ n in atTop, lower b ≤ (ν n : Measure ℝ).real (Ioi b))
    (x : ℝ) (hx : 0 ≤ x) : 0 < (μ : Measure ℝ).real (Ioi x) :=
  (positive x hx).trans_le (strict_limit conv fun b hb => bound b (hx.trans_lt hb))

/-- A fixed positive mass above twice the target beats the geometric loss.
This argument needs neither a density nor an explicit lower rate. -/
theorem roots (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) (hi : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (tail : ∀ b : ℝ, 0 ≤ b → 0 < μ.real (Ioi b)) :
    Tendsto (fun n : ℕ => (∫ x : ℝ, x ^ n ∂μ) ^ ((n : ℝ)⁻¹)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  let b := max a 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm := tail (2 * b) (by positivity)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hm)] with n hn he
  have hn' : 0 ≤ᵐ[μ] (fun x : ℝ => x ^ n) :=
    hs.mono fun x hx => pow_nonneg hx _
  have h : b ^ n ≤ ∫ x : ℝ, x ^ n ∂μ := by
    calc
      _ = (1 / 2 : ℝ) ^ n * (2 * b) ^ n := by rw [← mul_pow]; ring_nf
      _ ≤ μ.real (Ioi (2 * b)) * (2 * b) ^ n :=
        mul_le_mul_of_nonneg_right he.le (by positivity)
      _ = ∫ _ in Ioi (2 * b), (2 * b) ^ n ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in Ioi (2 * b), x ^ n ∂μ := by
        refine integral_mono_ae (integrable_const _) (hi n).integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact pow_le_pow_left₀ (by positivity) (le_of_lt hx) n
      _ ≤ _ := setIntegral_le_integral (hi n) hn'
  refine (le_max_left a 1).trans ?_
  apply le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg (integral_nonneg_of_ae hn') _)
  rw [Real.rpow_inv_natCast_pow (integral_nonneg_of_ae hn') hn.ne']
  exact h

end GramLimit.Reflection
