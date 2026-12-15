/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoWhittaker
public import GororobaMath.Analysis.CataldoTranslation
public import GororobaMath.Analysis.CataldoResidual

/-!
# Coulomb equation for the confluent columns

The Euler derivative multiplies coefficient n by n. The Kummer
recurrence then identifies the two series for (zD + b) D and zD + a.
-/

@[expose] public section

open Complex Filter Topology
namespace GororobaMath.Cataldo

noncomputable section

namespace KummerSeries

def nextSeries (p : FormalMultilinearSeries ℂ ℂ ℂ) :=
  (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries p.derivSeries

theorem next_coeff (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    (nextSeries p).coeff n = (n + 1 : ℂ) * p.coeff (n + 1) := by
  change p.derivSeries.coeff n 1 = _
  rw [FormalMultilinearSeries.derivSeries_coeff_one, nsmul_eq_mul]
  push_cast
  rfl

theorem advance {p : FormalMultilinearSeries ℂ ℂ ℂ} {f : ℂ → ℂ}
    (h : HasFPowerSeriesOnBall f p 0 ⊤) :
    HasFPowerSeriesOnBall (deriv f) (nextSeries p) 0 ⊤ :=
  (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall h.fderiv

theorem sum_coeff {p : FormalMultilinearSeries ℂ ℂ ℂ} {f : ℂ → ℂ}
    (h : HasFPowerSeriesOnBall f p 0 ⊤) (z : ℂ) :
    HasSum (fun n => z ^ n * p.coeff n) (f z) := by
  simpa only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
    using h.hasSum (y := z) (by simp)

theorem euler {p : FormalMultilinearSeries ℂ ℂ ℂ} {f : ℂ → ℂ}
    (h : HasFPowerSeriesOnBall f p 0 ⊤) (z c : ℂ) :
    HasSum (fun n : ℕ => z ^ n * ((n : ℂ) + c) * p.coeff n)
      (z * deriv f z + c * f z) := by
  have he : HasSum (fun n : ℕ => z ^ n * n * p.coeff n) (z * deriv f z) := by
    have ht := (sum_coeff (advance h) z).mul_left z
    have hn : HasSum (fun n : ℕ => z ^ (n + 1) * (↑(n + 1 : ℕ) : ℂ) * p.coeff (n + 1))
        (z * deriv f z) := by
      convert ht using 1
      ext1 n
      rw [next_coeff, pow_succ]
      push_cast
      ring
    simpa using (hasSum_nat_add_iff (f := fun n : ℕ => z ^ n * n * p.coeff n) 1).mp hn
  convert he.add ((sum_coeff h z).mul_left c) using 1
  ext1 n
  ring

end KummerSeries

open KummerSeries

private theorem step (a b : ℂ) (n : ℕ) :
    (n + b) * (n + 1) * regularizedHGFunCoeff {a} {b} (n + 1) =
      (n + a) * regularizedHGFunCoeff {a} {b} n := by
  by_cases hb : b = -n
  · subst b
    rw [regularizedHGFunCoeff_eq_zero_right {a} {-↑n} n 0 (by simp)]
    ring
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hk : b + n ≠ 0 := by exact mt eq_neg_of_add_eq_zero_left hb
  rw [regularizedHGFunCoeff_add_one (by simpa using hb)]
  simp only [Multiset.map_singleton, Multiset.prod_singleton]
  field_simp
  ring

/-- The regularized Kummer equation includes singular lower parameters. -/
theorem kummer_equation (a b z : ℂ) :
    let f := regularizedHGFun {a} {b}
    z * deriv (deriv f) z + b * deriv f z = z * deriv f z + a * f z := by
  let p := regularizedHGFunSeries {a} {b}
  have hr : p.radius = ⊤ := radius_regularizedHGFunSeries_eq_top (by simp)
  have h : HasFPowerSeriesOnBall (regularizedHGFun {a} {b}) p 0 ⊤ := by
    rw [← hr]
    exact p.hasFPowerSeriesOnBall (by rw [hr]; simp)
  apply (euler (advance h) z b).unique
  convert euler h z a using 1
  ext1 n
  rw [next_coeff]
  unfold p
  rw [regularizedHGFunSeries_coeff]
  linear_combination z ^ n * step a b n

theorem radial_unit (μ κ y : ℂ) :
    y * deriv (deriv (coulombUnit μ κ)) y + (1 + 2 * μ) * deriv (coulombUnit μ κ) y =
      (y + 2 * whittakerShift κ) * coulombUnit μ κ y := by
  let F := seriesW μ κ
  let g := fun x : ℂ => exp (-x) * Gamma (1 + 2 * μ)
  have ha (x : ℂ) : AnalyticAt ℂ F x :=
    analyticAt_regularizedHGFun_of_card_le (by simp) _
  have hg (x : ℂ) : HasDerivAt g (-g x) x := by
    simpa [g] using ((hasDerivAt_id' x).neg.cexp.mul_const (Gamma (1 + 2 * μ)))
  have hx (x : ℂ) : HasDerivAt (fun t : ℂ => 2 * t) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
  have hf (x : ℂ) := (ha (2 * x)).differentiableAt.hasDerivAt.comp x (hx x)
  have h₁ (x : ℂ) := (hg x).mul (hf x)
  have he : deriv (coulombUnit μ κ) =
      fun x => -g x * F (2 * x) + g x * (deriv F (2 * x) * 2) :=
    funext fun x => (h₁ x).deriv
  have h₂ := ((hg y).neg.mul (hf y)).add ((hg y).mul
    (((ha (2 * y)).deriv.differentiableAt.hasDerivAt.comp y (hx y)).mul_const 2))
  have hk : 2 * y * deriv (deriv F) (2 * y) + (1 + 2 * μ) * deriv F (2 * y) =
      2 * y * deriv F (2 * y) + argW μ κ * F (2 * y) := kummer_equation _ _ _
  have h₃ := h₂.congr_of_eventuallyEq (f₁ := deriv (coulombUnit μ κ))
    (by rw [he]; exact Filter.EventuallyEq.rfl)
  rw [h₃.deriv, he]
  change _ = _ * (g y * F (2 * y))
  unfold argW at hk
  simp only [Function.comp_apply, Pi.neg_apply]
  linear_combination 2 * g y * hk

/-- The potential includes the constant energy term. -/
def coulombPotential (μ κ y : ℂ) :=
  1 + (4 / 3) * κ / y + (μ ^ 2 - 1 / 4) / y ^ 2

def coulombColumn (μ κ y : ℂ) := y ^ (1 / 2 + μ) * coulombUnit μ κ y

theorem unit_analytic (μ κ z : ℂ) : AnalyticAt ℂ (coulombUnit μ κ) z := by
  have hs : AnalyticAt ℂ (seriesW μ κ) (2 * z) :=
    analyticAt_regularizedHGFun_of_card_le (by simp) _
  exact (((analyticAt_id.neg).cexp).mul analyticAt_const).mul
    (hs.comp (analyticAt_const.mul analyticAt_id))

theorem column_derivs (μ κ : ℂ) {y : ℂ} (hy : y ∈ slitPlane) :
    HasDerivAt (coulombColumn μ κ) (deriv (coulombColumn μ κ) y) y ∧
    HasDerivAt (deriv (coulombColumn μ κ))
      (coulombPotential μ κ y * coulombColumn μ κ y) y := by
  let r := 1 / 2 + μ
  let f := coulombUnit μ κ
  have ha (x : ℂ) : AnalyticAt ℂ f x := unit_analytic μ κ x
  have hp (x s : ℂ) (hx : x ∈ slitPlane) :
      HasDerivAt (fun z => z ^ s) (s * x ^ (s - 1)) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).cpow_const (c := s) hx
  have hd (x : ℂ) (hx : x ∈ slitPlane) :=
    (hp x r hx).mul (ha x).differentiableAt.hasDerivAt
  refine ⟨(hd y hy).differentiableAt.hasDerivAt, ?_⟩
  have h₂ := (((hp y (r - 1) hy).const_mul r).mul (ha y).differentiableAt.hasDerivAt).add
    ((hp y r hy).mul (ha y).deriv.differentiableAt.hasDerivAt)
  have he := h₂.congr_of_eventuallyEq (f₁ := deriv (coulombColumn μ κ)) (by
    filter_upwards [isOpen_slitPlane.mem_nhds hy] with x hx
    exact (hd x hx).deriv)
  have hn := slitPlane_ne_zero hy
  have hk : y * deriv (deriv f) y + (1 + 2 * μ) * deriv f y =
      (y + 2 * whittakerShift κ) * f y := radial_unit μ κ y
  unfold whittakerShift at hk
  convert he using 1
  change coulombPotential μ κ y * (y ^ r * f y) = _
  rw [cpow_sub (r - 1) 1 hn, cpow_sub r 1 hn, cpow_one]
  unfold coulombPotential
  dsimp only [r]
  rw [show deriv (deriv f) y = ((y + 2 * (2 / 3 * κ)) * f y -
    (1 + 2 * μ) * deriv f y) / y by rw [eq_div_iff hn]; linear_combination hk]
  field_simp
  ring

/-- The normalization cancels from the equation but stays in the data. -/
def outgoingSeries (μ κ : ℂ) (y : ℝ) :=
  (2 : ℂ) ^ whittakerShift κ * coulombW μ κ (2 * y)

private theorem combine (μ κ : ℂ) {y : ℝ} (hy : 0 < y) :
    outgoingSeries μ κ y = whittakerCoeff (-μ) κ * coulombColumn (-μ) κ y +
      whittakerCoeff μ κ * coulombColumn μ κ y := by
  unfold outgoingSeries
  rw [← whittaker_scale μ κ hy, whittaker_connection μ κ y hy.le]
  have hn := ofReal_ne_zero.mpr hy.ne'
  have hp : (y : ℂ) ^ (1 / 2 + μ) = (y : ℂ) ^ (1 / 2 - μ) * (y : ℂ) ^ (2 * μ) := by
    rw [← cpow_add _ _ hn]
    ring_nf
  unfold coulombColumn
  rw [hp, ← sub_eq_add_neg]
  ring

/-- Both signed columns and the normalized W obey the same radial equation. -/
theorem coulomb_equation (μ κ : ℂ) {y : ℝ} (hy : 0 < y) :
    (∀ ν : ℂ, HasDerivAt (deriv (coulombColumn ν κ))
      (coulombPotential ν κ y * coulombColumn ν κ y) (y : ℂ)) ∧
    HasDerivAt (outgoingSeries μ κ) (deriv (outgoingSeries μ κ) y) y ∧
    HasDerivAt (deriv (outgoingSeries μ κ))
      ((1 + (4 / 3) * κ / y + (μ ^ 2 - 1 / 4) / (y : ℂ) ^ 2) *
        outgoingSeries μ κ y) y := by
  have hd (ν : ℂ) {x : ℝ} (hx : 0 < x) :=
    column_derivs ν κ (ofReal_mem_slitPlane.mpr hx)
  have h₁ (x : ℝ) (hx : 0 < x) :=
    ((((hd (-μ) hx).1.comp_ofReal.const_mul (whittakerCoeff (-μ) κ)).add
      ((hd μ hx).1.comp_ofReal.const_mul (whittakerCoeff μ κ))).congr_of_eventuallyEq
        (f₁ := outgoingSeries μ κ) (by
          filter_upwards [lt_mem_nhds hx] with t ht
          exact combine μ κ ht))
  refine ⟨fun ν => (hd ν hy).2, (h₁ y hy).differentiableAt.hasDerivAt, ?_⟩
  have h₂ := (((hd (-μ) hy).2.comp_ofReal.const_mul (whittakerCoeff (-μ) κ)).add
    ((hd μ hy).2.comp_ofReal.const_mul (whittakerCoeff μ κ))).congr_of_eventuallyEq
      (f₁ := deriv (outgoingSeries μ κ)) (by
        filter_upwards [lt_mem_nhds hy] with t ht
        exact (h₁ t ht).deriv)
  convert h₂ using 1
  rw [combine μ κ hy]
  unfold coulombPotential
  ring

/-- The constant core subtracts the full logarithmic curvature,
including the square of the frequency shift. -/
def flatCore (C κ : ℂ) :=
  indicialBase C - (whittakerShift κ + whittakerShift κ ^ 2)

theorem flat_residual {C μ : ℂ} (hm : μ ^ 2 = indicialBase C + 1 / 4)
    (κ y : ℂ) (hy : y ≠ 0) :
    flatCore C κ / y ^ 2 = coulombPotential μ κ y -
      (1 + 2 * whittakerShift κ / y +
        (whittakerShift κ + whittakerShift κ ^ 2) / y ^ 2) := by
  unfold flatCore coulombPotential whittakerShift
  rw [hm]
  field_simp
  ring

/-- Difference between the rational and Coulomb residuals after the
common carrier curvature cancels. -/
def tailDefect (C κ : ℂ) (y : ℝ) :=
  carrierResidual C (physicalShift C) κ y -
    flatCore C κ / (y : ℂ) ^ 2

/-- The translation removes the inverse-cube term. The translated
Coulomb pole contributes at order κ²/y² and the static part at κ²/y⁴. -/
theorem tail_comparison {C : ℂ} (hb : indicialBase C ≠ 0) {a : ℝ} (ha : 0 < a) :
    (∃ M N : ℝ, 0 < M ∧ 0 < N ∧ ∀ᶠ κ : ℂ in 𝓝 0, ∀ y ≥ a,
      ‖tailDefect C κ y‖ ≤ ‖κ‖ ^ 2 * (M / y ^ 2 + N / y ^ 4)) ∧
    ∀ y ≥ a, tailDefect C 0 y = 0 ∧ HasDerivAt (fun κ => tailDefect C κ y) 0 0 := by
  let h := physicalShift C
  obtain ⟨R, hr, he⟩ := (translated_shift C h hb rfl).2
  let P := fun t => -(4 / 3 : ℂ) * h * pole h t
  let Q := fun t => inverseQuartic C - 3 * inverseCube C * h / 2 + t * R t
  have hp : ContinuousAt P 0 := by unfold P pole; fun_prop (disch := simp)
  have hq : ContinuousAt Q 0 := by unfold Q; fun_prop
  have e : ∀ᶠ t in 𝓝 0, translatedTail C h t 0 = t ^ 2 * Q t ∧
      ‖P t‖ < ‖P 0‖ + 1 ∧ ‖Q t‖ < ‖Q 0‖ + 1 := by
    filter_upwards [he, hp.norm.eventually (gt_mem_nhds (by linarith : ‖P 0‖ < ‖P 0‖ + 1)),
      hq.norm.eventually (gt_mem_nhds (by linarith : ‖Q 0‖ < ‖Q 0‖ + 1))] with t ht p q
    refine ⟨?_, p, q⟩
    rw [ht]
    unfold Q
    ring
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp e
  have small : ∀ᶠ κ : ℂ in 𝓝 0, ‖κ‖ < δ * a :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using mul_pos hd ha))
  let D := fun (y : ℝ) (κ : ℂ) =>
    P (κ / y) / (y : ℂ) ^ 2 + Q (κ / y) / (y : ℂ) ^ 4
  have bounds : ∀ᶠ κ : ℂ in 𝓝 0, ∀ y ≥ a, tailDefect C κ y = κ ^ 2 * D y κ ∧
      ‖D y κ‖ ≤ (‖P 0‖ + 1) / y ^ 2 + (‖Q 0‖ + 1) / y ^ 4 := by
    filter_upwards [small] with κ hk y hy
    have yp := ha.trans_le hy
    have yn : ‖(y : ℂ)‖ = y := by rw [norm_real, Real.norm_eq_abs, abs_of_pos yp]
    obtain ⟨ht, p, q⟩ := hδ (y := κ / y) (by
      rw [dist_zero_right, norm_div, yn, div_lt_iff₀ yp]
      exact hk.trans_le (mul_le_mul_of_nonneg_left hy hd.le))
    constructor
    · unfold tailDefect carrierResidual residualCore flatCore whittakerShift
      change (translatedTail C h (κ / y) 0 + _ - _ - _) / _ - _ = _
      rw [ht]
      unfold D P h
      ring
    · unfold D
      apply (norm_add_le _ _).trans
      rw [norm_div, norm_div, norm_pow, norm_pow, yn]
      exact add_le_add (div_le_div_of_nonneg_right p.le (by positivity))
        (div_le_div_of_nonneg_right q.le (by positivity))
  constructor
  · refine ⟨‖P 0‖ + 1, ‖Q 0‖ + 1, by positivity, by positivity, ?_⟩
    filter_upwards [bounds] with κ hk y hy
    rw [(hk y hy).1, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hk y hy).2 (by positivity)
  · intro y hy
    have h0 : tailDefect C 0 y = 0 := by rw [(bounds.self_of_nhds y hy).1]; ring
    refine ⟨h0, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
    have hc : ContinuousAt (D y) 0 := by
      apply ContinuousAt.add
      · exact (ContinuousAt.comp_of_eq hp (by fun_prop) (by simp)).div_const _
      · exact (ContinuousAt.comp_of_eq hq (by fun_prop) (by simp)).div_const _
    have hz : Tendsto (fun κ => κ * D y κ) (𝓝[≠] 0) (𝓝 0) := by
      simpa using! (continuousAt_id.mul hc).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    apply hz.congr'
    filter_upwards [bounds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with κ hk hn
    rw [slope_def_field, h0, (hk y hy).1]
    have hκ : κ ≠ 0 := hn
    field_simp
    ring


private def scaledSlope (μ κ z : ℂ) :=
  (1 / 2 + μ) * coulombUnit μ κ z + z * deriv (coulombUnit μ κ) z

private theorem slope_formula (μ κ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (coulombColumn μ κ) z = z ^ (1 / 2 + μ) / z * scaledSlope μ κ z := by
  have h := ((hasDerivAt_id' z).cpow_const (c := 1 / 2 + μ) hz).mul
    (unit_analytic μ κ z).differentiableAt.hasDerivAt
  have hn := slitPlane_ne_zero hz
  rw [show deriv (coulombColumn μ κ) z = _ from h.deriv, cpow_sub _ _ hn, cpow_one]
  unfold scaledSlope
  field_simp

def columnWronskian (μ κ z : ℂ) :=
  coulombColumn (-μ) κ z * deriv (coulombColumn μ κ) z -
  deriv (coulombColumn (-μ) κ) z * coulombColumn μ κ z

private theorem wronskian_remove (μ κ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    columnWronskian μ κ z =
      coulombUnit (-μ) κ z * scaledSlope μ κ z - scaledSlope (-μ) κ z * coulombUnit μ κ z := by
  have hn := slitPlane_ne_zero hz
  have he : z ^ (1 / 2 + -μ) * z ^ (1 / 2 + μ) = z := by
    rw [← cpow_add _ _ hn, show (1 / 2 + -μ) + (1 / 2 + μ) = 1 by ring, cpow_one]
  unfold columnWronskian
  rw [slope_formula _ _ hz, slope_formula _ _ hz]
  unfold coulombColumn
  generalize z ^ (1 / 2 + -μ) = u at he ⊢
  generalize z ^ (1 / 2 + μ) = v at he ⊢
  field_simp
  linear_combination (coulombUnit (-μ) κ z * scaledSlope μ κ z -
    scaledSlope (-μ) κ z * coulombUnit μ κ z) * he

theorem column_wronskian (μ κ : ℂ) {y : ℝ} (hy : 0 < y)
    (hp : Gamma (1 + 2 * μ) ≠ 0) (hm : Gamma (1 + 2 * -μ) ≠ 0) :
    columnWronskian μ κ y = 2 * μ := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t : ℝ => columnWronskian μ κ t) 0 x := by
    have h := ofReal_mem_slitPlane.mpr hx
    obtain ⟨a, b⟩ := column_derivs (-μ) κ h
    obtain ⟨c, d⟩ := column_derivs μ κ h
    have he : coulombPotential (-μ) κ x = coulombPotential μ κ x := by
      simp [coulombPotential]
    rw [he] at b
    exact (complex_wronskian_derivative _ _ _ _ _ _ a c b d).comp_ofReal
  let F := fun z => coulombUnit (-μ) κ z * scaledSlope μ κ z -
    scaledSlope (-μ) κ z * coulombUnit μ κ z
  have hc (ν : ℂ) : ContinuousAt (scaledSlope ν κ) 0 :=
    (continuousAt_const.mul (unit_analytic ν κ 0).continuousAt).add
      (continuousAt_id.mul (unit_analytic ν κ 0).deriv.continuousAt)
  have hf : ContinuousAt F 0 :=
    ((unit_analytic (-μ) κ 0).continuousAt.mul (hc μ)).sub
      ((hc (-μ)).mul (unit_analytic μ κ 0).continuousAt)
  have ht : Tendsto (fun t : ℝ => F t) (𝓝[>] 0) (𝓝 (F 0)) :=
    hf.tendsto.comp (by
      simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have he : columnWronskian μ κ y = F 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (isOpen_Ioi.is_const_of_deriv_eq_zero (f := fun t : ℝ => columnWronskian μ κ t)
      isPreconnected_Ioi (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hy ht).trans
        (wronskian_remove μ κ (ofReal_mem_slitPlane.mpr ht))
  rw [he]
  simp only [F, scaledSlope, (coulombUnit_at_zero (κ := κ) hp).2,
    (coulombUnit_at_zero (κ := κ) hm).2]
  ring

/-- The predicted growing coefficient for the positive signed column. -/
def growingCoeff (μ κ : ℂ) :=
  (2 : ℂ) ^ (whittakerShift κ - (1 / 2 + μ)) * Gamma (1 + 2 * μ) / Gamma (argW μ κ)

theorem growing_factor {μ : ℂ} (hn : μ ≠ 0) (κ : ℂ) :
    2 * growingCoeff μ κ = whittakerCoeff (-μ) κ * (2 * μ) := by
  unfold whittakerCoeff growingCoeff
  rw [neg_neg, show -2 * -μ = 2 * μ by ring, add_comm 1 (2 * μ),
    Gamma_add_one _ (mul_ne_zero two_ne_zero hn)]
  rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [show whittakerShift κ + (1 / 2 + -μ) =
    1 + (whittakerShift κ - (1 / 2 + μ)) by ring, cpow_add _ _ two_ne_zero, cpow_one]
  ring

theorem outgoing_wronskian (μ κ : ℂ) (hn : μ ≠ 0) {y : ℝ} (hy : 0 < y)
    (hp : Gamma (1 + 2 * μ) ≠ 0) (hm : Gamma (1 + 2 * -μ) ≠ 0) :
    outgoingSeries μ κ y * deriv (coulombColumn μ κ) y -
      deriv (outgoingSeries μ κ) y * coulombColumn μ κ y = 2 * growingCoeff μ κ := by
  have hd (ν : ℂ) := (column_derivs ν κ (ofReal_mem_slitPlane.mpr hy)).1.comp_ofReal
  have he := (((hd (-μ)).const_mul (whittakerCoeff (-μ) κ)).add
    ((hd μ).const_mul (whittakerCoeff μ κ))).congr_of_eventuallyEq
      (f₁ := outgoingSeries μ κ) (by
        filter_upwards [lt_mem_nhds hy] with t ht
        exact combine μ κ ht)
  rw [he.deriv, combine μ κ hy]
  calc
    _ = whittakerCoeff (-μ) κ * columnWronskian μ κ y := by unfold columnWronskian; ring
    _ = _ := by
      rw [column_wronskian μ κ hy hp hm]
      exact (growing_factor hn κ).symm

/-- The two Wronskians characterize the series without subtracting
nearly equal growing solutions at large radius. -/
theorem series_characterization (μ κ : ℂ) (hn : μ ≠ 0) {y : ℝ} (hy : 0 < y)
    (hp : Gamma (1 + 2 * μ) ≠ 0) (hm : Gamma (1 + 2 * -μ) ≠ 0) (u v : ℂ) :
    (u = outgoingSeries μ κ y ∧ v = deriv (outgoingSeries μ κ) y) ↔
    ∀ ν ∈ ({μ, -μ} : Set ℂ), u * deriv (coulombColumn ν κ) y -
      v * coulombColumn ν κ y = 2 * growingCoeff ν κ := by
  have p := outgoing_wronskian μ κ hn hy hp hm
  have m := outgoing_wronskian (-μ) κ (neg_ne_zero.mpr hn) hy hm (by simpa)
  have eq : outgoingSeries (-μ) κ =ᶠ[𝓝 y] outgoingSeries μ κ := by
    filter_upwards [lt_mem_nhds hy] with x hx
    rw [combine (-μ) κ hx, combine μ κ hx, neg_neg, add_comm]
  rw [eq.eq_of_nhds, eq.deriv_eq] at m
  constructor
  · rintro ⟨rfl, rfl⟩ ν h
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact p
    · rw [Set.mem_singleton_iff.mp h]
      exact m
  intro h
  have a := h μ (by simp)
  have b := h (-μ) (by simp)
  have d := column_wronskian μ κ hy hp hm
  unfold columnWronskian at d
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hn)
    rw [← d]
    linear_combination coulombColumn (-μ) κ y * (a - p) - coulombColumn μ κ y * (b - m)
  · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hn)
    rw [← d]
    linear_combination deriv (coulombColumn (-μ) κ) y * (a - p) -
      deriv (coulombColumn μ κ) y * (b - m)

end
end GororobaMath.Cataldo
