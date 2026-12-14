/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoGrowth
public import GororobaMath.Analysis.CataldoComparison

/-!
# Absolute Whittaker normalization at infinity

The quotient of a scaled column by the normalized ray solution has a
finite limit. Its derivative tends to the constant Wronskian minus twice
the growing coefficient. The mean value bound forces this difference to zero.
-/

@[expose] public section

open Complex Filter Topology
namespace GororobaMath.Cataldo

noncomputable section

private theorem limit_slope {f f' : ℝ → ℂ} {u d : ℂ} (hu : Tendsto f atTop (𝓝 u))
    (hd : Tendsto f' atTop (𝓝 d)) (hf : ∀ᶠ y in atTop, HasDerivAt f (f' y) y) : d = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have hb := (hd.eventually (Metric.ball_mem_nhds d (half_pos hp))).and hf
  obtain ⟨a, ha⟩ := eventually_atTop.1 hb
  let g := fun x : ℝ => f x - x * d
  have he : ∀ᶠ y : ℝ in atTop, ‖f (y + 1) - f y - d‖ ≤ ‖d‖ / 2 := by
    filter_upwards [eventually_ge_atTop a] with y hy
    have hm := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (f' := fun x => f' x - d) (C := ‖d‖ / 2)
      (fun x hx => ((ha x hx).2.sub (by
        simpa using (ofRealCLM.hasDerivAt.mul_const d : HasDerivAt _ _ x))).hasDerivWithinAt)
      (fun x hx => by simpa [Metric.mem_ball, dist_eq_norm] using
        (show dist (f' x) d ≤ ‖d‖ / 2 from (ha x hx).1.le))
      (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr (show a ≤ y + 1 by linarith))
    rw [show g (y + 1) - g y = f (y + 1) - f y - d by unfold g; push_cast; ring,
      add_sub_cancel_left, norm_one, mul_one] at hm
    exact hm
  have he' := le_of_tendsto (((((hu.comp (tendsto_atTop_add_const_right atTop 1
    tendsto_id)).sub hu).sub_const d)).norm) he
  simp only [sub_self, zero_sub, norm_neg] at he'
  linarith

def drag (κ : ℂ) (y : ℝ) := 1 + whittakerShift κ / (y : ℂ)

private theorem decay_deriv (κ : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (decay κ) (-drag κ y * decay κ y) y := by
  have hp := ofReal_mem_slitPlane.mpr hy
  have h := (((hasDerivAt_id' (y : ℂ)).neg.cexp).mul
    ((hasDerivAt_id' (y : ℂ)).cpow_const (c := -whittakerShift κ) hp)).comp_ofReal
  convert h using 1
  · rfl
  unfold decay drag
  simp only [Pi.neg_apply, cpow_sub _ _ (slitPlane_ne_zero hp), cpow_one, div_eq_mul_inv]
  ring

private theorem decay_sq (κ : ℂ) {y : ℝ} (hy : 0 < y) :
    carrierSquare (-(4 / 3) * κ) y = decay κ y ^ 2 := by
  unfold decay carrierSquare whittakerShift
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'), ← ofReal_log hy.le,
    ← exp_add, sq, ← exp_add]
  congr 1
  ring

def RaySolution (C κ : ℂ) (a : ℝ) (v : ℝ → ℂ) : Prop :=
  Tendsto v atTop (𝓝 1) ∧ ∀ y ≥ a, HasDerivAt v (deriv v y) y ∧
    HasDerivAt (fun z => carrierSquare (-(4 / 3) * κ) z * deriv v z)
      (carrierSquare (-(4 / 3) * κ) y * (flatCore C κ / (y : ℂ) ^ 2) * v y) y

private theorem restored {C μ κ : ℂ} {v : ℝ → ℂ} {a y : ℝ}
    (hm : μ ^ 2 = indicialBase C + 1 / 4) (ha : 0 < a) (hv : RaySolution C κ a v)
    (hy : a ≤ y) :
    HasDerivAt (decay κ * v) (decay κ y * (deriv v y - drag κ y * v y)) y ∧
    HasDerivAt (fun z => decay κ z * (deriv v z - drag κ z * v z))
      (coulombPotential μ κ y * (decay κ y * v y)) y := by
  have hp := ha.trans_le hy
  have hn := ofReal_ne_zero.mpr hp.ne'
  have hd := decay_deriv κ hp
  obtain ⟨h₁, h₂⟩ := hv.2 y hy
  have h0 : decay κ y ≠ 0 := mul_ne_zero (exp_ne_zero _) (cpow_ne_zero_iff.mpr (.inl hn))
  have ht : HasDerivAt (drag κ) (-whittakerShift κ / (y : ℂ) ^ 2) y := by
    convert (((hasDerivAt_const y (whittakerShift κ)).div
      ofRealCLM.hasDerivAt hn).const_add 1) using 1
    all_goals simp [drag, funext_iff]
  constructor
  · convert hd.mul h₁ using 1
    ring
  have hf := ((h₂.div hd h0).sub ((ht.mul hd).mul h₁)).congr_of_eventuallyEq
    (f₁ := fun z => decay κ z * (deriv v z - drag κ z * v z)) (by
      filter_upwards [lt_mem_nhds hp] with z hz
      have h : decay κ z ≠ 0 := mul_ne_zero (exp_ne_zero _)
        (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hz.ne')))
      simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, decay_sq κ hz]
      field_simp
     )
  rw [decay_sq κ hp, flat_residual hm κ y hn] at hf
  convert hf using 1
  simp only [Pi.mul_apply, drag]
  field_simp
  ring

private def wr (ν κ : ℂ) (v : ℝ → ℂ) (y : ℝ) :=
  (decay κ y * v y) * deriv (coulombColumn ν κ) y -
    (decay κ y * (deriv v y - drag κ y * v y)) * coulombColumn ν κ y

private theorem wr_const {C ν κ : ℂ} {v : ℝ → ℂ} {a : ℝ}
    (hm : ν ^ 2 = indicialBase C + 1 / 4) (ha : 0 < a) (hv : RaySolution C κ a v)
    {y z : ℝ} (hy : a ≤ y) (hz : a ≤ z) : wr ν κ v y = wr ν κ v z := by
  have hd : ∀ x ∈ Set.Ici a, HasDerivWithinAt (wr ν κ v) 0 (Set.Ici a) x := by
    intro x hx
    obtain ⟨h, h'⟩ := restored hm ha hv hx
    obtain ⟨p, p'⟩ := column_derivs ν κ (ofReal_mem_slitPlane.mpr (ha.trans_le hx))
    apply HasDerivAt.hasDerivWithinAt
    convert (h.mul p'.comp_ofReal).sub (h'.mul p.comp_ofReal) using 1
    all_goals first | rfl | (simp only [Pi.mul_apply]; ring)
  have hb := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (fun _ _ => le_of_eq norm_zero) hz hy
  simpa [sub_eq_zero] using hb

theorem ray_wronskian {C ν κ : ℂ} {v : ℝ → ℂ} {a y : ℝ}
    (hm : ν ^ 2 = indicialBase C + 1 / 4) (ha : 0 < a) (hv : RaySolution C κ a v)
    (hy : a ≤ y) (hg : Grows ν κ) :
    (decay κ y * v y) * deriv (coulombColumn ν κ) y -
      (decay κ y * (deriv v y - drag κ y * v y)) * coulombColumn ν κ y =
        2 * growingCoeff ν κ := by
  let q := fun z : ℝ => decay κ z * coulombColumn ν κ z
  have ht : Tendsto (drag κ) atTop (𝓝 1) := by
    unfold drag
    simpa [drag, div_eq_mul_inv] using ((inv_ray.const_mul (whittakerShift κ)).const_add 1)
  have hq : Tendsto q atTop (𝓝 (growingCoeff ν κ)) := hg.1
  have he := ((ht.const_mul 2).mul hq).mul hv.1
  have hl := (he.const_sub (wr ν κ v y)).div (hv.1.pow 2) (by simp)
  have hu := hq.div hv.1 one_ne_zero
  have hd := limit_slope hu hl ?_
  · suffices wr ν κ v y - 2 * growingCoeff ν κ = 0 from sub_eq_zero.mp this
    simpa using hd
  filter_upwards [eventually_ge_atTop a, hv.1.eventually_ne one_ne_zero] with z hz hn
  have hp := ha.trans_le hz
  have hf := (column_derivs ν κ (ofReal_mem_slitPlane.mpr hp)).1.comp_ofReal
  convert (((decay_deriv κ hp).mul hf).div (hv.2 z hz).1 hn) using 1
  rw [wr_const hm ha hv hy hz]
  unfold wr q
  simp only [Pi.mul_apply, Pi.div_apply]
  ring

theorem ray_identification {C μ κ : ℂ} {v : ℝ → ℂ} {a : ℝ}
    (hm : μ ^ 2 = indicialBase C + 1 / 4)
    (lo : 4.90 ≤ 2 * μ.re) (hi : 2 * μ.re ≤ 4.91) (hk : ‖κ‖ < 0.03)
    (ha : 0 < a) (hv : RaySolution C κ a v) (y : ℝ) (hy : a ≤ y) :
    v y = outgoingSeries μ κ y / decay κ y ∧
    deriv v y = deriv (outgoingSeries μ κ) y / decay κ y + drag κ y * v y := by
  have hp := ha.trans_le hy
  have hn : μ ≠ 0 := by intro h; rw [h, zero_re] at lo; norm_num at lo
  have hg : Gamma (1 + 2 * μ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num; linarith)
  have hj : Gamma (1 + 2 * -μ) ≠ 0 := by
    apply Gamma_ne_zero
    intro n he
    have e := congrArg re he
    norm_num at e
    by_cases h : n ≤ 3
    · have h' : (n : ℝ) ≤ 3 := by exact_mod_cast h
      linarith
    · have h' : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
      linarith
  obtain ⟨gp, gm⟩ := signed_growth lo hi hk
  have e := (series_characterization μ κ hn hp hg hj (decay κ y * v y)
    (decay κ y * (deriv v y - drag κ y * v y))).mpr (by
      intro ν h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact ray_wronskian hm ha hv hy gp
      · exact ray_wronskian (by rw [neg_sq]; exact hm) ha hv hy gm)
  have hd : decay κ y ≠ 0 := mul_ne_zero (exp_ne_zero _)
    (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hp.ne')))
  rw [← e.1, ← e.2]
  simp [hd, mul_div_cancel_left₀]

open Set in
theorem whittaker_ray {C μ : ℂ} {a : ℝ}
    (hm : μ ^ 2 = indicialBase C + 1 / 4)
    (lo : 4.90 ≤ 2 * μ.re) (hi : 2 * μ.re ≤ 4.91) (ha : 0 < a) :
    ∃ S : ℂ → RayOp, ∀ᶠ κ in 𝓝 0,
      (∀ f x, S κ f x = ∫ t in (0 : ℝ)..x.val,
        coulombKernel C κ (a / 2) x t * IccExtend zero_le_one f t) ∧
      IsUnit (1 - S κ) ∧
      ∀ y ≥ a, rayValue a (resolved S κ) y = outgoingSeries μ κ y / decay κ y ∧
        deriv (rayValue a (resolved S κ)) y = deriv (outgoingSeries μ κ) y / decay κ y +
          drag κ y * rayValue a (resolved S κ) y := by
  have hb : indicialBase C ≠ 0 := by
    intro he
    rw [he, zero_add] at hm
    have h : (μ - 1 / 2) * (μ + 1 / 2) = 0 := by linear_combination hm
    rcases mul_eq_zero.mp h with h | h
    · rw [sub_eq_zero.mp h] at lo
      norm_num at lo
    · rw [eq_neg_of_add_eq_zero_left h] at lo
      norm_num at lo
  obtain ⟨_, S, h, hv, _⟩ := outgoing_comparison hb ha
  refine ⟨S, ?_⟩
  filter_upwards [h, hv, Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 0.03)]
    with κ hk hv' ht
  exact ⟨hk.2.1, hk.2.2.2, ray_identification hm lo hi
    (by simpa [Metric.mem_ball] using ht) ha ⟨hv'.2.1, hv'.2.2⟩⟩

end
end GororobaMath.Cataldo
