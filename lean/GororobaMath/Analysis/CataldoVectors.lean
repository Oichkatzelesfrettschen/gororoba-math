/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoConnection

/-!
# Cauchy data in the two matching charts

A solution with zero initial data stays zero on each compact interval.
A nonzero normalization at infinity rules out that initial pair.
-/

@[expose] public section

open Complex Filter Topology Set
namespace GororobaMath.Cataldo

noncomputable section

theorem ray_data_ne_zero {r : ℝ} {W B g : ℝ → ℂ}
    (ha : ContinuousOn (fun t => (W t)⁻¹) (Ioi (r / 2)))
    (hb : ContinuousOn B (Ioi (r / 2)))
    (hd : ∀ t > r / 2, HasDerivAt g ((W t)⁻¹ * (W t * deriv g t)) t ∧
      HasDerivAt (fun x => W x * deriv g x) (B t * g t) t)
    (hg : Tendsto g atTop (𝓝 1)) (hr : 0 < r) {c : ℂ} (hc : c ≠ 0) (d : ℂ) :
    (c * g r, c * (deriv g r - d * g r)) ≠ (0, 0) := by
  intro h
  obtain ⟨x, y⟩ := Prod.mk.inj h
  have e := (mul_eq_zero.mp x).resolve_left hc
  have f := (mul_eq_zero.mp y).resolve_left hc
  apply flux_pair_ne _ _ _ _ ha hb hd hg (half_lt_self hr)
  simp [e, show deriv g r = 0 by simpa [e] using f]

def unscaledCarrier (k : ℂ) (x : ℝ) :=
  exp (-k * x - whittakerShift k * Real.log x)

def unscaledResidual (C k : ℂ) (x : ℝ) :=
  residualCore C (physicalShift C) k (1 / x) / (x : ℂ) ^ 2

def NormalizedRay (C k : ℂ) (r : ℝ) (v : ℝ → ℂ) : Prop :=
  Tendsto v atTop (𝓝 1) ∧ ∀ x > r / 2, DifferentiableAt ℝ v x ∧
    HasDerivAt (fun t => unscaledCarrier k t ^ 2 * deriv v t)
      (unscaledCarrier k x ^ 2 * unscaledResidual C k x * v x) x

theorem restored_derivative {C k : ℂ} {r : ℝ} {v : ℝ → ℂ} (hr : 0 < r)
    (hv : NormalizedRay C k r v) :
    HasDerivAt (fun x => unscaledCarrier k x * v x)
      (unscaledCarrier k r * (deriv v r - (k + whittakerShift k / r) * v r)) r := by
  have h := (((hasDerivAt_id' r).ofReal_comp.const_mul (-k)).sub
    ((Real.hasDerivAt_log hr.ne').ofReal_comp.const_mul (whittakerShift k))).cexp
  simp only [Pi.sub_apply, ofReal_one, ofReal_inv] at h
  have e := h.mul (hv.2 r (half_lt_self hr)).1.hasDerivAt
  unfold unscaledCarrier
  convert e using 1
  ring

theorem unscaled_vectors (C : ℂ) :
    ∀ᶠ r : ℝ in atTop, ∀ k : ℂ, ∀ v : ℝ → ℂ, NormalizedRay C k r v →
      (unscaledCarrier k r * v r,
        unscaledCarrier k r * (deriv v r - (k + whittakerShift k / r) * v r)) ≠ (0, 0) := by
  let h := physicalShift C
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2 * ‖h‖),
    eventually_gt_atTop (2 * ‖h + 1‖), eventually_gt_atTop (2 * ‖h + 4 / 3‖)]
    with r hr h₀ h₁ h₂
  intro k v hv
  let W := fun x => unscaledCarrier k x ^ 2
  have hw : ContinuousOn W (Ioi (r / 2)) := by
    intro x hx
    have pos := (half_pos hr).trans (show r / 2 < x from hx)
    apply ContinuousAt.continuousWithinAt
    unfold W unscaledCarrier
    fun_prop (disch := exact pos.ne')
  have nz (x : ℝ) : W x ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have reg : ContinuousOn (unscaledResidual C k) (Ioi (r / 2)) := by
    intro x hx
    have pos := (half_pos hr).trans (show r / 2 < x from hx)
    have hn := ofReal_ne_zero.mpr pos.ne'
    have pn (d : ℂ) (hd : 2 * ‖d‖ < r) : 1 + d * (1 / (x : ℂ)) ≠ 0 := by
      intro e
      have de : d = -(x : ℂ) := by
        field_simp at e
        linear_combination e
      rw [de, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos pos] at hd
      linarith [show r / 2 < x from hx]
    apply ContinuousAt.continuousWithinAt
    unfold unscaledResidual residualCore translatedTail exteriorNumerator pole
    fun_prop (disch := first
      | exact hn
      | exact pow_ne_zero _ hn
      | exact pn _ h₀
      | exact pn _ h₁
      | exact pn _ h₂)
  apply ray_data_ne_zero (W := W) (hw.inv₀ fun x _ => nz x) (hw.mul reg) _ hv.1 hr
    (exp_ne_zero _)
  intro t ht
  rw [inv_mul_cancel_left₀ (nz t)]
  exact ⟨(hv.2 t ht).1.hasDerivAt, (hv.2 t ht).2⟩

private theorem gamma_gap {μ : ℂ} (hs : ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + 2 * μ‖) :
    Gamma (1 + 2 * μ) ≠ 0 := by
  apply Gamma_ne_zero
  intro n e
  have h := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hs ((n : ℤ) + 1)))
  apply h
  push_cast
  linear_combination e

theorem shared_vectors {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : 2 < μ) (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ∃ u H D G E Q T : Bidisk, ∃ R : ℂ → ℂ,
      ContinuousAt R 0 ∧ R 0 = D (2, 2) / ρ^4 ∧
      (let b := -121 / 9 + 2 * C / 9 - C ^ 2 / 32
       let c := 2014 / 81 - 43 * C / 216 + 3 * C ^ 2 / 64
       2 * R 0 = ((-c / (2 * μ * (μ ^ 2 - 1)) - 2 * (4/3) * b / (μ * (4 * μ ^ 2 - 1)) +
        3 * b ^ 2 / (2 * μ * (μ ^ 2 - 1) * (4 * μ ^ 2 - 1)) : ℝ) : ℂ)) ∧
      PhysicalSeries C ρ u ∧ ColumnAt (2*μ) u H D ∧ ColumnAt (-(2*μ)) u G E ∧
      SelectedColumn (2*μ) C ρ H D ∧ SelectedColumn (-(2*μ)) C ρ G E ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ S : ℂ → RayOp,
        AnalyticAt ℂ (fun k => signedMinor μ ρ H D a S k / signedWronskian μ ρ H D G E a k) 0 ∧
        AnalyticAt ℂ (connectionRatio μ ρ H D G E a S) 0 ∧
        connectionRatio μ ρ H D G E a S 0 = 2 ^ (-2 * (μ : ℂ)) * Gamma (-↑μ) / Gamma μ ∧
        HasDerivAt (connectionRatio μ ρ H D G E a S)
          (whittakerRatio μ 0 * (2 / 3 * Real.pi * tan (Real.pi * (μ : ℂ)))) 0 ∧
        ∀ᶠ r : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℂ, ‖k‖ < δ →
          let p := ((r : ℂ)⁻¹ / ρ, k * r / ρ)
          let L := logColumn (-(2*μ)) G E p
          let U := logColumn (2*μ) H D p
          let A := logSlope (-(2*μ)) G E T p 0
          let B := logSlope (2*μ) H D Q p 0
          let v := rayValue a (resolved S k)
          let l := signedColumn (-↑μ) ρ G E k
          let h := signedColumn μ ρ H D k
          let g := connectionRatio μ ρ H D G E a S k
          RowAction C (physicalShift C) (a / 2) k (S k) ∧ IsUnit (1 - S k) ∧
          g ≠ 0 ∧ (decay k a * v a, decay k a * (deriv v a - drag k a * v a)) ≠ (0, 0) ∧
          (l a + g * h a, deriv l a + g * deriv h a) ≠ (0, 0) ∧
          signedWronskian μ ρ H D G E a k ≠ 0 ∧ signedMinor μ ρ H D a S k ≠ 0 ∧
          (∃ b : ℂ, b = signedMinor μ ρ H D a S k / signedWronskian μ ρ H D G E a k ∧
            b ≠ 0 ∧ decay k a * v a = b * (l a + g * h a) ∧
            decay k a * (deriv v a - drag k a * v a) = b * (deriv l a + g * deriv h a)) ∧
          readSeries p D = k^2 * R k ∧ readSeries p E = -(k^2 * R k) ∧
          (∀ w : ℝ → ℂ, NormalizedRay C k r w →
            (unscaledCarrier k r * w r,
              unscaledCarrier k r * (deriv w r - (k + whittakerShift k / r) * w r)) ≠ (0, 0)) ∧
          HasDerivAt L A 0 ∧ HasDerivAt U B 0 ∧
          ∀ c : ℂ, (L 0 + c * U 0,
            (r : ℂ)⁻¹ * (A + L 0 / 2) + c * ((r : ℂ)⁻¹ * (B + U 0 / 2))) ≠ (0, 0) := by
  have hb := real_base_ne_zero C
  have hs : ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + 2 * μ‖ :=
    neutral_gap lo hi eq (by simp; norm_num)
  have hn : ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + 2 * -(μ : ℂ)‖ := by
    intro k
    rw [← norm_neg]
    simpa [mul_neg, add_comm] using hs (-k)
  have ind : (μ : ℂ) ^ 2 = indicialBase C + 1 / 4 := by
    rw [indicial_identity]
    exact_mod_cast eq
  have lower : 4.90 ≤ 2 * (μ : ℂ).re := by
    rw [ofReal_re]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 4 - C ≥ 0 by linarith)]
  have upper : 2 * (μ : ℂ).re ≤ 4.91 := by
    rw [ofReal_re]
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 4 - C ≥ 0 by linarith)]
  filter_upwards [self_mem_nhdsWithin, small_resonance lo hi hm eq] with ρ hr h
  obtain ⟨u, H, D, G, E, Q, T, hu, hp, hm', posCol, negCol, R, hc, hz, coeff, window⟩ := h
  refine ⟨u, H, D, G, E, Q, T, R, hc, hz, coeff, hu, hp, hm', posCol, negCol, ?_⟩
  filter_upwards [self_mem_nhdsWithin, column_comparison hb hs (show ρ ≠ 0 from hr)
    hu hp posCol.1 posCol.2.2.1 hm' negCol.1 negCol.2.2.1] with a ha j
  have pos : 0 < a := ha
  obtain ⟨S, action, minor, analytic, val, slope⟩ :=
    connection_comparison hb ind lower upper pos j.1 j.2
  have nz : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have basis := (signed_basis pos nz (gamma_gap hs) (gamma_gap hn) j.1 j.2).2
  have wr : AnalyticAt ℂ (signedWronskian μ ρ H D G E a) 0 :=
    (j.2.1.mul j.1.2.1).sub (j.2.2.1.mul j.1.1)
  refine ⟨S, minor.div wr basis.self_of_nhds, analytic, val, slope, ?_⟩
  filter_upwards [window, eventually_gt_atTop 0, unscaled_vectors C] with r w pr ray
  obtain ⟨δ, hδ, sub⟩ := Metric.eventually_nhds_iff.mp (w.and (action.and basis))
  refine ⟨δ, hδ, ?_⟩
  intro k hkδ
  obtain ⟨wk, hk, bk⟩ := sub (y := k) (by simpa using hkδ)
  obtain ⟨x, y, scale⟩ := connection_data bk hk.2.2.1
  refine ⟨hk.1, hk.2.1, neg_ne_zero.mpr (div_ne_zero hk.2.2.2 hk.2.2.1),
    x, y, bk, hk.2.2.1, scale, wk.2.2.2.1, wk.2.2.2.2, ray k, wk.2.2.1, wk.2.1, fun c => ?_⟩
  simpa using inner_data_ne_zero (ofReal_ne_zero.mpr pr.ne') wk.1 c

end

end GororobaMath.Cataldo
