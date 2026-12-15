/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoVectors
public import GororobaMath.Analysis.CataldoWidth

/-!
# Positive overlap of the scaled and physical rays

For positive real k the moving cutoff a / k corresponds to a in the
scaled chart. The carrier ratio stays constant in physical radius.
The radial derivative gains one more factor k.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology Set
namespace GororobaMath.Cataldo
noncomputable section

def conversion (k : ℝ) := exp (whittakerShift k * Real.log k)

theorem overlap_coefficients (C : ℂ) {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    unscaledCarrier k x = conversion k * decay k (k * x) ∧
    unscaledCarrier k x ^ 2 = conversion k ^ 2 * carrierSquare (-(4 / 3) * k) (k * x) ∧
    unscaledResidual C k x = (k : ℂ)^2 * carrierResidual C (physicalShift C) k (k * x) ∧
    (k : ℂ) + whittakerShift k / x = (k : ℂ) * drag k (k * x) := by
  have kn := ofReal_ne_zero.mpr hk.ne'
  have xn := ofReal_ne_zero.mpr hx.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold unscaledCarrier conversion decay
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (mul_pos hk hx).ne'),
      ← ofReal_log (mul_pos hk hx).le, Real.log_mul hk.ne' hx.ne', ← exp_add, ← exp_add]
    push_cast
    congr 1
    ring
  · unfold unscaledCarrier conversion carrierSquare whittakerShift
    rw [Real.log_mul hk.ne' hx.ne', sq, sq, ← exp_add, ← exp_add, ← exp_add]
    push_cast
    congr 1
    ring
  · unfold unscaledResidual carrierResidual
    rw [ofReal_mul, show (k : ℂ) / (k * x) = 1 / (x : ℂ) by field_simp]
    field_simp
  · unfold drag
    rw [ofReal_mul]
    field_simp

private theorem pull_deriv {k x : ℝ} {u : ℝ → ℂ} (du : DifferentiableAt ℝ u (k * x)) :
    HasDerivAt (fun t => u (k * t)) ((k : ℂ) * deriv u (k * x)) x := by
  simpa [Function.comp_def, Complex.real_smul] using
    du.hasDerivAt.scomp x ((hasDerivAt_id' x).const_mul k)

theorem pull_flux {C : ℂ} {a k : ℝ} (ha : 0 < a) (hk : 0 < k) {u : ℝ → ℂ}
    (hu : Tendsto u atTop (𝓝 1))
    (hd : ∀ y > a / 2, DifferentiableAt ℝ u y ∧
      HasDerivAt (fun z => carrierSquare (-(4 / 3) * k) z * deriv u z)
        (carrierSquare (-(4 / 3) * k) y * carrierResidual C (physicalShift C) k y * u y) y) :
    NormalizedRay C k (a / k) (fun t => u (k * t)) := by
  have move {x : ℝ} (hx : x > a / k / 2) : a / 2 < k * x := by
    rw [div_right_comm] at hx
    exact (div_lt_iff₀' hk).mp hx
  refine ⟨hu.comp (tendsto_id.const_mul_atTop hk), fun x hx => ?_⟩
  have pos := (half_pos (div_pos ha hk)).trans hx
  obtain ⟨d, e⟩ := hd _ (move hx)
  refine ⟨(pull_deriv d).differentiableAt, ?_⟩
  have comp := e.scomp x ((hasDerivAt_id' x).const_mul k)
  have p := comp.const_mul (conversion k ^ 2 * k)
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t =>
    conversion k ^ 2 * k * (carrierSquare (-(4 / 3) * k) (k * t) * deriv u (k * t)))
  · obtain ⟨_, sqc, res, _⟩ := overlap_coefficients C hk pos
    rw [sqc, res]
    simp only [Complex.real_smul, mul_one, Function.comp_def] at p
    convert p using 1
    ring
  · filter_upwards [lt_mem_nhds hx] with t ht
    rw [(pull_deriv (hd _ (move ht)).1).deriv,
      (overlap_coefficients C hk ((half_pos (div_pos ha hk)).trans ht)).2.1]
    ring


theorem positive_overlap (C : ℂ) {a : ℝ} (ha : 0 < a) (S : ℂ → RayOp) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, RowAction C (physicalShift C) (a/2) k (S k) →
      IsUnit (1 - S k) →
      let u := rayValue a (resolved S k)
      let v := fun t => u (k * t)
      NormalizedRay C k (a / k) v ∧
      Tendsto (fun x => unscaledCarrier k x ^ 2 * deriv v x) atTop (𝓝 0) ∧
      ∀ x ≥ a / k, deriv v x = (k : ℂ) * deriv u (k * x) ∧
        unscaledCarrier k x * v x = conversion k * (decay k (k * x) * u (k * x)) ∧
        HasDerivAt (fun t => unscaledCarrier k t * v t)
          (conversion k * k * (decay k (k * x) *
            (deriv u (k * x) - drag k (k * x) * u (k * x)))) x := by
  have lim : Tendsto (fun k : ℝ => (k : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  let h := physicalShift C
  filter_upwards [self_mem_nhdsWithin, lim.eventually (physical_kernel C h _ (half_pos ha)),
    lim.eventually (residual_cont C h (half_pos ha))] with k hk ker reg
  intro act unit u v
  have pos : 0 < k := hk
  have fix : resolved S k = 1 + S k (resolved S k) := by
    have e : (1 - S k) (resolved S k) = 1 := by
      unfold resolved
      rw [← mul_apply_eq_comp, Ring.isUnit_iff_mul_inverse_cancel.mp unit]
      rfl
    exact sub_eq_iff_eq_add.mp e
  obtain ⟨hc, hu, eq⟩ := row_ray C h k (half_pos ha) (resolved S k) (resolved S k)
    ker.1 (fun x => by
      have e := congrArg (fun w : TailData => w x) fix
      rw [ContinuousMap.add_apply, ContinuousMap.one_apply, act _ x] at e
      exact e)
  have jet := ray_flux C h k u (half_pos ha) hc reg eq
  have ray : NormalizedRay C k (a / k) v := pull_flux ha pos hu
    (fun y hy => ⟨(jet y hy).2.2.1.differentiableAt, (jet y hy).2.2.2⟩)
  refine ⟨ray, ?_, fun x hx => ?_⟩
  · let W := carrierSquare (-(4 / 3) * (k : ℂ))
    let H := fun y => W y * carrierResidual C h k y * u y
    have hi : Tendsto (fun y => ∫ s in Ici y, H s) atTop (𝓝 0) :=
      tendsto_integral_Ici_zero tendsto_id
    have hn := (hi.neg.comp (tendsto_id.const_mul_atTop pos)).const_mul
      (conversion k ^ 2 * (k : ℂ))
    rw [neg_zero, mul_zero] at hn
    apply hn.congr'
    filter_upwards [eventually_gt_atTop (a / k)] with t ht
    have y := (half_lt_self ha).trans ((div_lt_iff₀' pos).mp ht)
    have d : deriv v t = (k : ℂ) * deriv u (k * t) :=
      (pull_deriv (jet _ y).2.2.1.differentiableAt).deriv
    rw [d, (overlap_coefficients C pos ((div_pos ha pos).trans ht)).2.1,
      (jet _ y).2.2.1.deriv]
    dsimp only [Function.comp_def, id_eq, W, H]
    rw [mul_assoc (conversion k ^ 2), mul_assoc (conversion k ^ 2) (carrierSquare _ _),
      mul_left_comm (carrierSquare _ _),
      mul_div_cancel₀ _ (jet _ y).1]
  have xp := (div_pos ha pos).trans_le hx
  have y : a / 2 < k * x := (div_lt_iff₀' pos).mp (by
    rw [div_right_comm]
    exact (half_lt_self (div_pos ha pos)).trans_le hx)
  have d : deriv v x = (k : ℂ) * deriv u (k * x) :=
    (pull_deriv (jet _ y).2.2.1.differentiableAt).deriv
  obtain ⟨e, _, _, dr⟩ := overlap_coefficients C pos xp
  refine ⟨d, by rw [e, mul_assoc], ?_⟩
  have localRay : NormalizedRay C k x v := by
    refine ⟨ray.1, ?_⟩
    intro t ht
    exact ray.2 t (by linarith)
  have diff := restored_derivative xp localRay
  rw [d, e, dr] at diff
  convert diff using 1
  dsimp only [v]
  ring

end
end GororobaMath.Cataldo
