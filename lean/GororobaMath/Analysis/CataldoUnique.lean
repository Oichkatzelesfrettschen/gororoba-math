/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoGerm

/-!
# Uniqueness of the analytic throat germ

Any throat mode `throatMode (3 / 2) ε H` whose normalized factor `throatFactor ε H`
is analytic at `0` with value `1` and which satisfies the radial second-order ODE on
the positive ray near `0` agrees with `compactMode C` and its derivative eventually on
`𝓝[>] 0`. Consequently, `neutral_solution_exists` specializes to any such germ.
-/

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
noncomputable section

private theorem throatMode_eq_cpow {ε : ℂ} {H : Bidisk} {z : ℂ} (hz : z ≠ 0) :
    throatMode (3 / 2) ε H z = z ^ (-1 / 4 : ℂ) * throatFactor ε H z := by
  unfold throatMode
  rw [Complex.cpow_def_of_ne_zero hz]
  congr 2
  ring

private theorem cpow_neg_quarter_pow_four_mul {z : ℂ} (hz : z ≠ 0) :
    (z ^ (-1 / 4 : ℂ)) ^ 4 * z = 1 := by
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_natCast_mul]
  have h1 : (4 : ℕ) * (Complex.log z * (-1 / 4 : ℂ)) = -Complex.log z := by
    push_cast
    ring
  rw [h1, Complex.exp_neg, Complex.exp_log hz, inv_mul_cancel₀ hz]

private theorem const_on_Ioo_of_hasDerivAt_zero {b : ℝ} {w : ℝ → ℂ}
    (hw : ∀ x ∈ Ioo 0 b, HasDerivAt w 0 x) {x y : ℝ}
    (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo 0 b) : w x = w y := by
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := w) isPreconnected_Ioo
    (fun _ hz => (hw _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (hw _ hz).deriv) hx hy

private theorem eventually_ofReal_nhdsGT {p : ℂ → Prop} (h : ∀ᶠ z : ℂ in 𝓝 0, p z) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, p (x : ℂ) := by
  have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto
  exact mem_nhdsWithin_of_mem_nhds (htend.eventually h)

theorem compact_mode_eq_throat {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi)
    {ε : ℂ} {H : Bidisk}
    (hQ : AnalyticAt ℂ (throatFactor ε H) 0)
    (hQ0 : throatFactor ε H 0 = 1)
    (hode : ∀ᶠ z : ℝ in 𝓝[>] 0,
      HasDerivAt (deriv (throatMode (3 / 2) ε H))
        (radialPotential C 0 0 z * throatMode (3 / 2) ε H z) (z : ℂ)) :
    ∀ᶠ x : ℝ in 𝓝[>] 0,
      compactMode C x = throatMode (3 / 2) ε H x ∧
      deriv (compactMode C) x = deriv (throatMode (3 / 2) ε H) x := by
  let P : ℂ → ℂ := compactFactor C
  let Q : ℂ → ℂ := throatFactor ε H
  let f : ℂ → ℂ := compactMode C
  let g : ℂ → ℂ := throatMode (3 / 2) ε H
  let A : ℂ → ℂ := fun z => P z * deriv Q z - deriv P z * Q z
  have hP : AnalyticAt ℂ P 0 := compact_factor_analytic hc
  have hP0 : P 0 = 1 := compactFactor_zero C
  have hA_an : AnalyticAt ℂ A 0 := (hP.mul hQ.deriv).sub (hP.deriv.mul hQ)
  have hQ_ne : ∀ᶠ z : ℂ in 𝓝 0, Q z ≠ 0 :=
    hQ.continuousAt.eventually_ne (by rw [hQ0]; exact one_ne_zero)
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0,
      x < 1 ∧
      AnalyticAt ℂ P (x : ℂ) ∧
      AnalyticAt ℂ Q (x : ℂ) ∧
      Q (x : ℂ) ≠ 0 ∧
      (liftValue (nearValue C) x = f x ∧
        liftSlope (nearValue C) (nearSlope C) x = deriv f x) ∧
      ((x : ℂ) ∈ slitPlane →
        HasDerivAt (deriv g) (radialPotential C 0 0 x * g x) (x : ℂ)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
      eventually_ofReal_nhdsGT hP.eventually_analyticAt,
      eventually_ofReal_nhdsGT hQ.eventually_analyticAt,
      eventually_ofReal_nhdsGT hQ_ne,
      throat_match hc,
      hode] with x hx hPx hQx hQnx hmatch hode_x
    exact ⟨hx.2, hPx, hQx, hQnx, hmatch, fun _ => hode_x⟩
  obtain ⟨b, hb0, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hg_diff : ∀ x ∈ Ioo 0 b, DifferentiableAt ℂ g (x : ℂ) := by
    intro x hx
    have hspec := hb hx
    have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hpow : DifferentiableAt ℂ (fun w : ℂ => w ^ (-1 / 4 : ℂ)) (x : ℂ) :=
      differentiableAt_id.cpow (differentiableAt_const (-1 / 4 : ℂ))
        (ofReal_mem_slitPlane.mpr hx.1)
    have hmul : DifferentiableAt ℂ (fun w : ℂ => w ^ (-1 / 4 : ℂ) * Q w) (x : ℂ) :=
      hpow.mul hspec.2.2.1.differentiableAt
    have heq : g =ᶠ[𝓝 (x : ℂ)] fun w : ℂ => w ^ (-1 / 4 : ℂ) * Q w :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz) fun w hw => throatMode_eq_cpow hw
    exact hmul.congr_of_eventuallyEq heq
  have hwronsk_factor : ∀ x ∈ Ioo 0 b,
      f x * deriv g x - deriv f x * g x = ((x : ℂ) ^ (-1 / 4 : ℂ)) ^ 2 * A x := by
    intro x hx
    have hspec := hb hx
    have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    let p : ℂ → ℂ := fun w => w ^ (-1 / 4 : ℂ)
    have hp : HasDerivAt p (deriv p (x : ℂ)) (x : ℂ) :=
      (differentiableAt_id.cpow (differentiableAt_const (-1 / 4 : ℂ))
        (ofReal_mem_slitPlane.mpr hx.1)).hasDerivAt
    have hf' : HasDerivAt f (deriv p (x : ℂ) * P x + p x * deriv P x) (x : ℂ) :=
      hp.mul hspec.2.1.differentiableAt.hasDerivAt
    have heq : g =ᶠ[𝓝 (x : ℂ)] fun w => p w * Q w :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz) fun w hw => throatMode_eq_cpow hw
    have hg' : HasDerivAt g (deriv p (x : ℂ) * Q x + p x * deriv Q x) (x : ℂ) :=
      (hp.mul hspec.2.2.1.differentiableAt.hasDerivAt).congr_of_eventuallyEq heq
    have hfg : g x = p x * Q x := throatMode_eq_cpow hz
    rw [hf'.deriv, hg'.deriv, hfg]
    change (p x * P x) * (deriv p x * Q x + p x * deriv Q x) -
      (deriv p x * P x + p x * deriv P x) * (p x * Q x) =
      p x ^ 2 * (P x * deriv Q x - deriv P x * Q x)
    ring
  let w : ℝ → ℂ := fun x =>
    liftValue (nearValue C) x * deriv g x - liftSlope (nearValue C) (nearSlope C) x * g x
  have hw_eq : ∀ x ∈ Ioo 0 b, w x = f x * deriv g x - deriv f x * g x := by
    intro x hx
    have hmatch := (hb hx).2.2.2.2.1
    simp only [w, hmatch.1, hmatch.2]
  have hw_deriv : ∀ x ∈ Ioo 0 b, HasDerivAt w 0 x := by
    intro x hx
    have hspec := hb hx
    have hxpos := hx.1
    have hu : compactU x ∈ Ioc (0 : ℝ) (1 / 2) := by
      unfold compactU
      exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 1 + x)).2 (by linarith [hspec.1])⟩
    have hlift := compact_lift hx.1 (near_compact_equation hc hu).1 (near_compact_equation hc hu).2
    have hg1 : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (x : ℂ)) x :=
      (hg_diff x hx).hasDerivAt.comp_ofReal
    have hg2 : HasDerivAt (fun t : ℝ => deriv g (t : ℂ))
        (radialPotential C 0 0 x * g (x : ℂ)) x :=
      (hspec.2.2.2.2.2 (ofReal_mem_slitPlane.mpr hx.1)).comp_ofReal
    convert (hlift.1.mul hg2).sub (hlift.2.mul hg1) using 1
    ring
  let W : ℂ := w (b / 2)
  have hb2 : b / 2 ∈ Ioo 0 b := ⟨half_pos hb0, half_lt_self hb0⟩
  have hW_const : ∀ x ∈ Ioo 0 b, f x * deriv g x - deriv f x * g x = W := by
    intro x hx
    rw [← hw_eq x hx]
    exact const_on_Ioo_of_hasDerivAt_zero hw_deriv hx hb2
  have hsq : ∀ x ∈ Ioo 0 b, A (x : ℂ) ^ 2 = (x : ℂ) * W ^ 2 := by
    intro x hx
    have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have h1 : W = ((x : ℂ) ^ (-1 / 4 : ℂ)) ^ 2 * A (x : ℂ) := by
      rw [← hW_const x hx, hwronsk_factor x hx]
    have h2 : W ^ 2 = ((x : ℂ) ^ (-1 / 4 : ℂ)) ^ 4 * A (x : ℂ) ^ 2 := by
      rw [h1]
      ring
    calc
      A (x : ℂ) ^ 2 = ((x : ℂ) ^ (-1 / 4 : ℂ)) ^ 4 * (x : ℂ) * A (x : ℂ) ^ 2 := by
        rw [cpow_neg_quarter_pow_four_mul hz, one_mul]
      _ = (x : ℂ) * (((x : ℂ) ^ (-1 / 4 : ℂ)) ^ 4 * A (x : ℂ) ^ 2) := by ring
      _ = (x : ℂ) * W ^ 2 := by rw [← h2]
  have hW_zero : W = 0 := by
    let F : ℂ → ℂ := fun z => A z ^ 2 - z * W ^ 2
    have hF_an : AnalyticAt ℂ F 0 := (hA_an.pow 2).sub (analyticAt_id.mul analyticAt_const)
    have hF_ev : ∀ᶠ x : ℝ in 𝓝[>] 0, F (x : ℂ) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hb0] with x hx
      simp only [F, hsq x hx, sub_self]
    have hF0 : F 0 = 0 := by
      have ht1 : Tendsto (fun x : ℝ => F (x : ℂ)) (𝓝[>] 0) (𝓝 (F 0)) := by
        have ht0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) :=
          Tendsto.mono_left (by simpa only [ofReal_zero] using
            (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto) nhdsWithin_le_nhds
        exact hF_an.continuousAt.tendsto.comp ht0
      have ht2 : Tendsto (fun x : ℝ => F (x : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (hF_ev.mono fun _ hx => hx.symm)
      exact tendsto_nhds_unique ht1 ht2
    have hA0 : A 0 = 0 := by
      have h0 : A 0 ^ 2 = 0 := by simpa [F] using hF0
      exact sq_eq_zero_iff.mp h0
    have hF_deriv_zero : HasDerivWithinAt (fun x : ℝ => F (x : ℂ)) 0 (Ioi 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ioi (0 : ℝ)) (0 : ℂ)).congr_of_eventuallyEq hF_ev
        (by simpa [ofReal_zero] using hF0)
    have hF_deriv_val : HasDerivAt F (-W ^ 2) 0 := by
      have h1 : HasDerivAt (fun z => A z ^ 2) ((2 : ℕ) * A 0 ^ (2 - 1) * deriv A 0) 0 :=
        hA_an.differentiableAt.hasDerivAt.pow 2
      have h2 : HasDerivAt (fun z => z * W ^ 2) (1 * W ^ 2) 0 :=
        (hasDerivAt_id (0 : ℂ)).mul_const (W ^ 2)
      convert h1.sub h2 using 1
      simp [hA0]
    have hF_deriv_real : HasDerivWithinAt (fun x : ℝ => F (x : ℂ)) (-W ^ 2) (Ioi 0) 0 :=
      hF_deriv_val.comp_ofReal.hasDerivWithinAt
    have hneg : -W ^ 2 = 0 :=
      (hF_deriv_real.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        (hF_deriv_zero.derivWithin (uniqueDiffWithinAt_Ioi 0))
    exact sq_eq_zero_iff.mp (neg_eq_zero.mp hneg)
  have hg_ne : ∀ x ∈ Ioo 0 b, g (x : ℂ) ≠ 0 := by
    intro x hx
    have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    unfold g
    rw [throatMode_eq_cpow hz, Complex.cpow_def_of_ne_zero hz]
    exact mul_ne_zero (Complex.exp_ne_zero _) (hb hx).2.2.2.1
  let R : ℝ → ℂ := fun x => f (x : ℂ) / g (x : ℂ)
  have hR_deriv : ∀ x ∈ Ioo 0 b, HasDerivAt R 0 x := by
    intro x hx
    have hf_diff : DifferentiableAt ℂ f (x : ℂ) :=
      (differentiableAt_id.cpow (differentiableAt_const (-1 / 4 : ℂ))
        (ofReal_mem_slitPlane.mpr hx.1)).mul (hb hx).2.1.differentiableAt
    have hdiv := (hf_diff.hasDerivAt.comp_ofReal).div
      ((hg_diff x hx).hasDerivAt.comp_ofReal) (hg_ne x hx)
    have hnum : deriv f (x : ℂ) * g (x : ℂ) - f (x : ℂ) * deriv g (x : ℂ) = 0 := by
      have h0 : f (x : ℂ) * deriv g (x : ℂ) - deriv f (x : ℂ) * g (x : ℂ) = 0 := by
        rw [hW_const x hx, hW_zero]
      linear_combination -h0
    simp only [hnum, zero_div] at hdiv
    exact hdiv
  let c : ℂ := R (b / 2)
  have hR_const : ∀ x ∈ Ioo 0 b, R x = c := fun x hx =>
    const_on_Ioo_of_hasDerivAt_zero hR_deriv hx hb2
  have hc_one : c = 1 := by
    have ht1 : Tendsto R (𝓝[>] 0) (𝓝 c) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hb0] with x hx
        exact (hR_const x hx).symm)
    have ht0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      Tendsto.mono_left (by simpa only [ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto) nhdsWithin_le_nhds
    have ht2 : Tendsto (fun x : ℝ => P (x : ℂ) / Q (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hq : Q 0 = 1 := hQ0
      have hdiv : Tendsto (fun z : ℂ => P z / Q z) (𝓝 0) (𝓝 (P 0 / Q 0)) :=
        hP.continuousAt.tendsto.div hQ.continuousAt.tendsto (by rw [hq]; exact one_ne_zero)
      simpa [hP0, hq, Function.comp_def] using hdiv.comp ht0
    have hReq : R =ᶠ[𝓝[>] 0] fun x : ℝ => P (x : ℂ) / Q (x : ℂ) := by
      filter_upwards [Ioo_mem_nhdsGT hb0] with x hx
      have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      have hpow_ne : (x : ℂ) ^ (-1 / 4 : ℂ) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hz]
        exact Complex.exp_ne_zero _
      simp only [R, f, g, compactMode, throatMode_eq_cpow hz]
      exact mul_div_mul_left _ _ hpow_ne
    exact tendsto_nhds_unique ht1 (ht2.congr' hReq.symm)
  filter_upwards [Ioo_mem_nhdsGT hb0] with x hx
  have hgx : g (x : ℂ) ≠ 0 := hg_ne x hx
  have hfg : f (x : ℂ) = g (x : ℂ) := by
    have h1 : f (x : ℂ) / g (x : ℂ) = 1 := by simpa [R, hc_one] using hR_const x hx
    exact (div_eq_one_iff_eq hgx).mp h1
  refine ⟨hfg, ?_⟩
  have h0 : g (x : ℂ) * (deriv g (x : ℂ) - deriv f (x : ℂ)) = 0 := by
    have hw0 : f (x : ℂ) * deriv g (x : ℂ) - deriv f (x : ℂ) * g (x : ℂ) = 0 := by
      rw [hW_const x hx, hW_zero]
    rw [hfg] at hw0
    linear_combination hw0
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hgx)).symm

theorem selected_ends {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi)
    {ε : ℂ} {H : Bidisk} (ha : AnalyticAt ℂ (throatFactor ε H) 0)
    (h0 : throatFactor ε H 0 = 1)
    (he : ∀ᶠ z : ℝ in 𝓝[>] 0,
      HasDerivAt (deriv (throatMode (3 / 2) ε H))
        (radialPotential C 0 0 z * throatMode (3 / 2) ε H z) (z : ℂ)) :
    CompactEnds C (throatMode (3 / 2) ε H) (nearValue C) (nearSlope C)
        (farValue C) (farSlope C) ∧
      MidpointJets C (nearValue C) (nearSlope C) (farValue C) (farSlope C) := by
  obtain ⟨l, r, nz, base, tg, th⟩ := compact_ends hc
  refine ⟨⟨l, r, nz, ?_, tg, th⟩, midpoint_jets C⟩
  filter_upwards [base, compact_mode_eq_throat hc ha h0 he] with x hx eq
  exact ⟨hx.1.trans eq.1, hx.2.trans eq.2⟩

theorem neutral_solution_throat :
    ∃ C ∈ Ioo thresholdLo thresholdHi,
      ∀ {ε : ℂ} {H : Bidisk},
        AnalyticAt ℂ (throatFactor ε H) 0 →
        throatFactor ε H 0 = 1 →
        (∀ᶠ z : ℝ in 𝓝[>] 0,
          HasDerivAt (deriv (throatMode (3 / 2) ε H))
            (radialPotential C 0 0 z * throatMode (3 / 2) ε H z) (z : ℂ)) →
        NeutralSolution C (throatMode (3 / 2) ε H) := by
  obtain ⟨C, hC, U, W, hU, hW, hodeU, hmatch⟩ := neutral_solution_exists
  refine ⟨C, hC, fun {ε H} hQ hQ0 hode => ?_⟩
  refine ⟨U, W, hU, hW, hodeU, ?_⟩
  filter_upwards [hmatch,
    compact_mode_eq_throat (Ioo_subset_Icc_self hC) hQ hQ0 hode] with b hb heq
  exact ⟨hb.1.trans heq.1, hb.2.trans heq.2⟩

/-- At a single interior stiffness the selected singular column decays
after continuation and retains its normalized regular partner. -/
theorem neutral_basis :
    ∃ C ∈ Ioo thresholdLo thresholdHi, ∃ ε : ℂ, ε ≠ 0 ∧ ∃ H G : Bidisk,
      NeutralSolution C (throatMode (3 / 2) ε H) ∧
      ∀ᶠ x : ℝ in 𝓝[>] 0,
        let f := throatMode (3 / 2) ε H
        let g := throatMode (-(3 / 2)) ε G
        f x * deriv g x - deriv f x * g x = 3 / 2 := by
  obtain ⟨C, hc, neutral⟩ := neutral_solution_throat
  obtain ⟨ε, ne, H, G, ah, _, ev⟩ := throat_basis C 0
  obtain ⟨h0, _, eq⟩ := ev.self_of_nhds
  obtain ⟨det, ode⟩ := eq 0 (by norm_num)
  refine ⟨C, hc, ε, ne, H (C, 0), G (C, 0), neutral ?_ h0 ?_, det⟩
  · exact ah.comp (f := fun z : ℂ => (((C : ℂ), (0 : ℂ)), z))
      (analyticAt_const.prod analyticAt_id)
  · filter_upwards [eventually_ofReal_nhdsGT ode, self_mem_nhdsWithin] with z hz pos
    exact (hz (ofReal_mem_slitPlane.mpr pos)).1

end
end GororobaMath.Cataldo
