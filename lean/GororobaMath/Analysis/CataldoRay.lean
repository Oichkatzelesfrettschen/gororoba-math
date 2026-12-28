/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoKernel
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Real derivatives of the normalized amplitude

Two lower limits isolate the flux density. The corresponding difference
of integrable tails supplies its integrability without differentiating
under an improper integral.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace GororobaMath.Cataldo

noncomputable section

private theorem tail_deriv {F : ℝ → ℂ} {b y : ℝ} (hy : b < y)
    (hint : IntegrableOn F (Ici b)) (hc : ContinuousAt F y) :
    HasDerivAt (fun z => ∫ s in Ici z, F s) (-F y) y := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mpr
      (hint.mono_set (fun _ h => h.1.le)))
    ⟨Ici b, Ici_mem_nhds hy, hint.aestronglyMeasurable⟩ hc
  have h := (hasDerivAt_const y (∫ s in Ioi b, F s)).sub hd
  rw [zero_sub] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with z hz
  simp only [Pi.sub_apply, integral_Ici_eq_integral_Ioi,
    intervalIntegral.integral_of_le (le_of_lt hz)]
  have hi : IntegrableOn F (Ioc b z) := hint.mono_set (fun _ hu => hu.1.le)
  have hj : IntegrableOn F (Ioi z) := hint.mono_set (fun _ hu => (lt_trans hz hu).le)
  have he := setIntegral_union (show Disjoint (Ioc b z) (Ioi z) from
    disjoint_left.mpr fun _ hu hv => (not_lt.mpr hu.2) hv) measurableSet_Ioi hi hj
  rw [Ioc_union_Ioi_eq_Ioi (le_of_lt hz)] at he
  rw [he, add_sub_cancel_left]

/-- A nonzero derivative of J separates the two integrable rows.
Their difference controls the tail of H near each interior point. -/
theorem split_tail (J H g : ℝ → ℂ) (a : ℝ)
    (hJ : ∀ y > a, HasDerivAt J (deriv J y) y ∧ deriv J y ≠ 0)
    (hH : ContinuousOn H (Ioi a))
    (he : ∀ y > a, IntegrableOn (fun s => (J s - J y) * H s) (Ici y) ∧
      g y = 1 + ∫ s in Ici y, (J s - J y) * H s) :
    ∀ y > a, IntegrableOn H (Ici y) ∧
      HasDerivAt g (-deriv J y * ∫ s in Ici y, H s) y ∧
      HasDerivAt (fun z => -(∫ s in Ici z, H s)) (H y) y := by
  have sep (y : ℝ) (hy : a < y) : ∃ b, a < b ∧ b < y ∧ J b ≠ J y := by
    have hn := ((hJ y hy).1.eventually_ne (c := J y) (hJ y hy).2).filter_mono
      (nhdsLT_le_nhdsNE y)
    exact (show ∀ᶠ b in 𝓝[<] y, a < b ∧ b < y ∧ J b ≠ J y from by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy),
        self_mem_nhdsWithin, hn] with b hb hb' hn'
      exact ⟨hb, hb', hn'⟩).exists
  have integrable (y : ℝ) (hy : a < y) : IntegrableOn H (Ici y) := by
    obtain ⟨b, hb, hby, hn⟩ := sep y hy
    have ib := (he b hb).1.mono_set (Ici_subset_Ici.mpr hby.le)
    have idif := ((he y hy).1.sub ib).const_mul (J b - J y)⁻¹
    apply Integrable.congr idif
    refine Eventually.of_forall fun s => ?_
    simp only [Pi.sub_apply]
    rw [show (J s - J y) * H s - (J s - J b) * H s = (J b - J y) * H s by ring,
      inv_mul_cancel_left₀ (sub_ne_zero.mpr hn)]
  let F := fun s => J s * H s
  have prod (y : ℝ) (hy : a < y) : IntegrableOn F (Ici y) := by
    apply Integrable.congr ((he y hy).1.add ((integrable y hy).const_mul (J y)))
    refine Eventually.of_forall fun s => ?_
    simp only [Pi.add_apply, F]
    ring
  intro y hy
  obtain ⟨b, hb, hby, _⟩ := sep y hy
  have hc := hH.continuousAt (Ioi_mem_nhds hy)
  have hd := tail_deriv hby (integrable b hb) hc
  have hf := tail_deriv hby (prod b hb) ((hJ y hy).1.continuousAt.mul hc)
  refine ⟨integrable y hy, ?_, by simpa using! hd.neg⟩
  have h := (hasDerivAt_const y (1 : ℂ)).add (hf.sub ((hJ y hy).1.mul hd))
  have e : 0 + (-F y - (deriv J y * (∫ s in Ici y, H s) + J y * -H y)) =
      -deriv J y * ∫ s in Ici y, H s := by unfold F; ring
  rw [e] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with z hz
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [(he z hz).2, ← integral_const_mul, ← integral_sub (prod z hz)
    ((integrable z hz).const_mul (J z))]
  simp only [F, sub_mul]

/-- Squared carrier with logarithmic exponent c. -/
def carrierSquare (c : ℂ) (s : ℝ) := Complex.exp ((-2 : ℂ) * s + c * Real.log s)

private def primitive (c : ℂ) (a y : ℝ) := ∫ v in a..y, (carrierSquare c v)⁻¹

private theorem inv_cont (c : ℂ) :
    ContinuousOn (fun v => (carrierSquare c v)⁻¹) (Ioi 0) := by
  unfold carrierSquare
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hn : x ≠ 0 := (show 0 < x from hx).ne'
  fun_prop (disch := first | exact hn | apply Complex.exp_ne_zero)

private theorem prim_deriv (c : ℂ) {a y : ℝ} (ha : 0 < a) (hy : a < y) :
    HasDerivAt (primitive c a) (carrierSquare c y)⁻¹ y := by
  have hc := inv_cont c
  have hp := ha.trans hy
  exact intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hy.le (hc.mono fun _ h => ha.trans_le h.1))
    (hc.stronglyMeasurableAtFilter isOpen_Ioi y hp) (hc.continuousAt (Ioi_mem_nhds hp))

private theorem factor_term (C h κ : ℂ) (g : ℝ → ℂ) {a y s : ℝ}
    (ha : 0 < a) (hy : a < y) (hs : y ≤ s) :
    let c := -(4 / 3) * κ
    outgoingTerm C h κ g y s = (primitive c a s - primitive c a y) *
      (carrierSquare c s * carrierResidual C h κ s * g s) := by
  let c := -(4 / 3) * κ
  have hp := ha.trans hy
  have hsp := hp.trans_le hs
  have hi {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
      IntervalIntegrable (fun t => (carrierSquare c t)⁻¹) volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc hv ((inv_cont c).mono fun _ h => hu.trans_le h.1)
  have eq : primitive c a s - primitive c a y = ∫ v in y..s, (carrierSquare c v)⁻¹ := by
    unfold primitive
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi ha hy.le) (hi hp hs),
      add_sub_cancel_left]
  have ef : (∫ v in y..s, Complex.exp ((-2 : ℂ) * (s - v : ℝ) + c * Real.log (s / v))) =
      carrierSquare c s * (primitive c a s - primitive c a y) := by
    rw [eq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hs] at hv
    dsimp only
    rw [Real.log_div hsp.ne' (hp.trans_le hv.1).ne', carrierSquare, carrierSquare,
      ← Complex.exp_neg, ← Complex.exp_add]
    push_cast
    ring_nf
  unfold outgoingTerm
  rw [ef]
  dsimp only [c]
  ring

/-- The derivative of the amplitude times the squared carrier equals
the negative flux tail. The second equation differentiates this product. -/
theorem row_flux (C h κ : ℂ) (g v : ℝ → ℂ) {a : ℝ} (ha : 0 < a)
    (hc : ContinuousOn g (Ici a)) (hr : ContinuousOn (carrierResidual C h κ) (Ioi a))
    (he : ∀ y ≥ a, IntegrableOn (outgoingTerm C h κ g y) (Ici y) ∧
      v y = 1 + ∫ s in Ici y, outgoingTerm C h κ g y s) :
    let W := carrierSquare (-(4 / 3) * κ)
    let H := fun y => W y * carrierResidual C h κ y * g y
    ∀ y > a, W y ≠ 0 ∧ IntegrableOn H (Ici y) ∧
      HasDerivAt v (-(∫ s in Ici y, H s) / W y) y ∧
      HasDerivAt (fun z => W z * deriv v z) (H y) y := by
  let c := -(4 / 3) * κ
  let W := carrierSquare c
  let H := fun y => W y * carrierResidual C h κ y * g y
  have hw : ContinuousOn W (Ioi a) := by
    unfold W carrierSquare
    fun_prop (disch := intro x hx; exact (ha.trans hx).ne')
  have aux := split_tail (primitive c a) H v a (by
    intro y hy
    rw [(prim_deriv c ha hy).deriv]
    exact ⟨prim_deriv c ha hy, inv_ne_zero (Complex.exp_ne_zero _)⟩)
    ((hw.mul hr).mul (hc.mono Ioi_subset_Ici_self)) (by
      intro y hy
      have eq : EqOn (outgoingTerm C h κ g y)
          (fun s => (primitive c a s - primitive c a y) * H s) (Ici y) :=
        fun _ hs => factor_term C h κ g ha hy hs
      exact ⟨(he y hy.le).1.congr_fun eq measurableSet_Ici,
        (he y hy.le).2.trans (congrArg (1 + ·) (setIntegral_congr_fun measurableSet_Ici eq))⟩)
  have hd (y : ℝ) (hy : a < y) : HasDerivAt v (-(∫ s in Ici y, H s) / W y) y := by
    rw [div_eq_mul_inv, neg_mul, mul_comm, ← neg_mul, ← (prim_deriv c ha hy).deriv]
    exact (aux y hy).2.1
  intro W' H' y hy
  refine ⟨Complex.exp_ne_zero _, (aux y hy).1, hd y hy, ?_⟩
  apply (aux y hy).2.2.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with z hz
  change W z * deriv v z = _
  rw [(hd z hz).deriv, mul_div_cancel₀ _ (show W z ≠ 0 from Complex.exp_ne_zero _)]

/-- The derivative of the amplitude times the squared carrier equals
the negative flux tail. The second equation differentiates this product. -/
theorem ray_flux (C h κ : ℂ) (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a)
    (hc : ContinuousOn g (Ici a)) (hr : ContinuousOn (carrierResidual C h κ) (Ioi a))
    (he : ∀ y ≥ a, IntegrableOn (outgoingTerm C h κ g y) (Ici y) ∧
      g y = 1 + ∫ s in Ici y, outgoingTerm C h κ g y s) :
    let W := carrierSquare (-(4 / 3) * κ)
    let H := fun y => W y * carrierResidual C h κ y * g y
    ∀ y > a, W y ≠ 0 ∧ IntegrableOn H (Ici y) ∧
      HasDerivAt g (-(∫ s in Ici y, H s) / W y) y ∧
      HasDerivAt (fun z => W z * deriv g z) (H y) y := by
  exact row_flux C h κ g g ha hc hr he

theorem flux_pair_ne {a : ℝ} (A B g p : ℝ → ℂ)
    (ha : ContinuousOn A (Ioi a)) (hb : ContinuousOn B (Ioi a))
    (hd : ∀ t > a, HasDerivAt g (A t * p t) t ∧ HasDerivAt p (B t * g t) t)
    (hg : Tendsto g atTop (𝓝 1)) {y : ℝ} (hy : a < y) : (g y, p y) ≠ 0 := by
  intro hz
  obtain ⟨b, hyb, hn⟩ := ((eventually_ge_atTop y).and
    (hg.eventually (isOpen_ne.mem_nhds (show (1 : ℂ) ≠ 0 from one_ne_zero)))).exists
  have sub : Icc y b ⊆ Ioi a := fun _ h => hy.trans_le h.1
  obtain ⟨K, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ha.prodMk hb).mono sub)
  let L : NNReal := ⟨K, (norm_nonneg _).trans (hk y ⟨le_rfl, hyb⟩)⟩
  let v := fun t (z : ℂ × ℂ) => (A t * z.2, B t * z.1)
  have lip (t : ℝ) (ht : t ∈ Ico y b) : LipschitzOnWith L (v t) univ := by
    have h := hk t ⟨ht.1, ht.2.le⟩
    rw [Prod.norm_def, max_le_iff] at h
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
    simp only [v, Prod.fst_sub, Prod.snd_sub, ← mul_sub, norm_mul]
    exact max_le (mul_le_mul h.1 (le_max_right _ _) (norm_nonneg _) L.val_nonneg)
      (mul_le_mul h.2 (le_max_left _ _) (norm_nonneg _) L.val_nonneg)
  let U := fun t => (g t, p t)
  have hu (t : ℝ) (ht : a < t) : HasDerivAt U (v t (U t)) t :=
    (hd t ht).1.prodMk (hd t ht).2
  have eq := ODE_solution_unique_of_mem_Icc_right (f := U) (g := fun _ => 0) lip
    (fun t ht => (hu t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hu t (hy.trans_le ht.1)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => by
      simp only [v, Prod.fst_zero, Prod.snd_zero, mul_zero, Prod.mk_zero_zero]
      exact (hasDerivAt_const t (0 : ℂ × ℂ)).hasDerivWithinAt) (fun _ _ => mem_univ _) hz
  exact hn (congrArg Prod.fst (eq (show b ∈ Icc y b from ⟨hyb, le_rfl⟩)))

theorem residual_cont (C h : ℂ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, ContinuousOn (carrierResidual C h κ) (Ioi a) := by
  have reg (d : ℂ) : ∀ᶠ κ : ℂ in 𝓝 0, ‖d * κ‖ < a := by
    have hc : Continuous (fun κ => ‖d * κ‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [reg h, reg (h + 1), reg (h + 4 / 3)] with κ h₀ h₁ h₂
  intro y hy
  have hp := ha.trans (show a < y from hy)
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have pole_ne (d : ℂ) (hd : ‖d * κ‖ < a) : 1 + d * (κ / y) ≠ 0 := by
    intro e
    have he : d * κ = -(y : ℂ) := by
      field_simp at e
      linear_combination e
    rw [he, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hd
    exact hd.not_ge (le_of_lt hy)
  apply ContinuousAt.continuousWithinAt
  unfold carrierResidual residualCore translatedTail exteriorNumerator pole
  fun_prop (disch := first
    | exact hn
    | exact pow_ne_zero _ hn
    | exact pole_ne _ h₀
    | exact pole_ne _ h₁
    | exact pole_ne _ h₂)

/-- Choose the lower cutoff strictly below the matching radius. Both real
derivatives then hold at that radius as two-sided derivatives. The data
pair is nonzero even when one component vanishes. -/
theorem outgoing_data (C h : ℂ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, ∃ T : TailData →L[ℂ] TailData,
      (∀ f x, T f x = ∫ t in (0 : ℝ)..x.val,
        physicalKernel C h κ (a / 2) x t * IccExtend zero_le_one f t) ∧
      VolterraBound T ((‖indicialBase C‖ + 1) / (a / 2)) ∧
      AnalyticAt ℂ (fun S : TailData →L[ℂ] TailData => Ring.inverse (1 - S) (1 : TailData)) T ∧
      let g := fun y : ℝ =>
        IccExtend zero_le_one (Ring.inverse (1 - T) (1 : TailData)) (a / 2 / y)
      let W := carrierSquare (-(4 / 3) * κ)
      let H := fun y => W y * carrierResidual C h κ y * g y
      Tendsto g atTop (𝓝 1) ∧ (∀ᶠ y in atTop, g y ≠ 0) ∧
      Tendsto (fun z => W z * deriv g z) atTop (𝓝 0) ∧
      ∀ y ≥ a, IntegrableOn (outgoingTerm C h κ g y) (Ici y) ∧
        g y = 1 + (∫ s in Ici y, outgoingTerm C h κ g y s) ∧
        W y ≠ 0 ∧ (g y, deriv g y) ≠ 0 ∧
        IntegrableOn H (Ici y) ∧ HasDerivAt g (-(∫ s in Ici y, H s) / W y) y ∧
        HasDerivAt (fun z => W z * deriv g z) (H y) y := by
  have hp := half_pos ha
  filter_upwards [outgoing_ray C h _ hp, residual_cont C h hp] with κ hk hr
  obtain ⟨T, hb, ht, han, hc, hg, he⟩ := hk
  let g := fun y : ℝ =>
    IccExtend zero_le_one (Ring.inverse (1 - T) (1 : TailData)) (a / 2 / y)
  let c := -(4 / 3) * κ
  let W := carrierSquare c
  let p := fun z => W z * deriv g z
  have hf := ray_flux C h κ g hp hc hr he
  have hw : ContinuousOn W (Ioi (a / 2)) := by
    unfold W carrierSquare
    fun_prop (disch := intro x hx; exact (hp.trans hx).ne')
  have hA := (inv_cont c).mono (Ioi_subset_Ioi hp.le)
  have hd (y : ℝ) (hy : a / 2 < y) :
      HasDerivAt g ((W y)⁻¹ * p y) y ∧ HasDerivAt p (W y * carrierResidual C h κ y * g y) y := by
    refine ⟨?_, (hf y hy).2.2.2⟩
    rw [show p y = W y * deriv g y from rfl, inv_mul_cancel_left₀ (hf y hy).1]
    exact (hf y hy).2.2.1.differentiableAt.hasDerivAt
  have lim : Tendsto p atTop (𝓝 0) := by
    let H := fun y => W y * carrierResidual C h κ y * g y
    have hi : Tendsto (fun y => ∫ s in Ici y, H s) atTop (𝓝 0) :=
      tendsto_integral_Ici_zero tendsto_id
    have hn := hi.neg
    rw [neg_zero] at hn
    apply hn.congr'
    filter_upwards [eventually_gt_atTop (a / 2)] with y hy
    unfold p
    rw [(hf y hy).2.2.1.deriv, mul_div_cancel₀ _ (hf y hy).1]
  refine ⟨T, ht, hb, han, hg, hg.eventually (isOpen_ne.mem_nhds one_ne_zero),
    lim, fun y hy => ?_⟩
  have hy' := (half_lt_self ha).trans_le hy
  refine ⟨(he y hy'.le).1, (he y hy'.le).2, (hf y hy').1, ?_, (hf y hy').2⟩
  intro eq
  apply flux_pair_ne _ _ _ _ hA (hw.mul hr) hd hg hy'
  change (g y, deriv g y) = (0, 0) at eq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
  change (g y, W y * deriv g y) = (0, 0)
  rw [h₁, h₂, mul_zero]

end

end GororobaMath.Cataldo
