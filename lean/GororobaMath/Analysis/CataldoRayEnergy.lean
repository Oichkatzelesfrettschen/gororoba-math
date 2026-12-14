/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoRealExclusion
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Rotated energy at stiffness 105/32

The physical spectral variable is z = s². Set x = (8 − 15i)t/17 and
differentiate the scaled column v = u/√x in log t. The equation has
sign v″ = Qv. The exterior datum is −v′/v. The bounds use the full disk
around q and every positive t on this ray.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace GororobaMath.Cataldo.PhysicalCount.RayEnergy

noncomputable section

def d : ℂ := ⟨8/17, -15/17⟩

def num (x : ℂ) :=
  let c : ℂ := 105 / 32
  2880 + (576*c + 14208)*x + (144*c^2 - 912*c + 55936)*x^2 +
    (216*c^2 - 1872*c + 75456)*x^3 + (81*c^2 - 648*c + 31104)*x^4

def den (x : ℂ) := 576*(x+1)^2*(3*x+4)^2

def staticQ (x : ℂ) := 1/4 + num x / den x

def Q (z : ℂ) (t : ℝ) :=
  staticQ (d*t) + z * ((d*t)^2/3 + 4*(d*t)/9)

theorem physical_axis (x : ℝ) (hx : 0 < x) :
    staticQ x = ((1/4 + x^2 * potential x : ℝ) : ℂ) := by
  simp only [staticQ, num, den, potential, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_sub]
  congr 1
  field_simp

set_option maxHeartbeats 1600000 in
-- Expand the degree-eight real polynomial after complex conjugation.
theorem cleared {t : ℝ} (ht : 0 ≤ t) :
    0 < ((num (d*t) - den (d*t)/4) * conj (den (d*t))).re := by
  norm_num [num, den, d, pow_succ, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [← sub_pos]
  ring_nf
  positivity

theorem static_bound {t : ℝ} (ht : 0 ≤ t) : 1/2 < (staticQ (d*t)).re := by
  have h := cleared ht
  have hd : den (d*t) ≠ 0 := by
    intro e
    simp [e] at h
  have hn := Complex.normSq_pos.mpr hd
  rw [staticQ, Complex.add_re, Complex.div_re (num _)]
  norm_num
  have hi := (lt_div_iff₀ hn).2 (show
      1/4 * Complex.normSq (den (d*t)) <
        (num (d*t)).re * (den (d*t)).re + (num (d*t)).im * (den (d*t)).im by
    rw [sub_mul, div_mul_eq_mul_div, Complex.mul_conj] at h
    norm_num [Complex.mul_re, Complex.normSq_apply] at h ⊢
    linarith)
  rw [add_div] at hi
  linarith

theorem spectral {z : ℂ} (hz : z ∈ closedBall q 0.0001) :
    0.0003 ≤ (z*d^2).re ∧ -0.0007 ≤ (z*d).re := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hz)
  norm_num [q, d, sq, Complex.mul_re, Complex.mul_im] at hr hi ⊢
  constructor <;> linarith

theorem coercive {z : ℂ} (hz : z ∈ closedBall q 0.0001) {t : ℝ} (ht : 0 ≤ t) :
    2/5 < (Q z t).re := by
  obtain ⟨a,b⟩ := spectral hz
  have he : Q z t = staticQ (d*t) + z*d^2 * (t:ℂ)^2 / 3 + 4*(z*d)*t/9 := by
    unfold Q
    ring
  rw [he]
  norm_num [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
  simp only [Complex.mul_re] at a b
  linarith [static_bound ht, mul_le_mul_of_nonneg_right a (sq_nonneg t),
    mul_le_mul_of_nonneg_right b ht, sq_nonneg (t - 14/9)]

/-- Derivatives use the logarithmic coordinate on the entire real line. -/
structure Column (z : ℂ) (u : ℝ → ℂ) : Prop where
  first : Differentiable ℝ u
  second : ∀ l, HasDerivAt (deriv u) (Q z (Real.exp l) * u l) l

namespace Column

variable {z : ℂ} {u : ℝ → ℂ}

theorem flux_deriv (h : Column z u) (l : ℝ) :
    HasDerivAt (cross u) ((Q z (Real.exp l)).re * ‖u l‖^2 + ‖deriv u l‖^2) l := by
  have d := (h.first l).hasDerivAt
  have e := (h.second l).mul
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt l d)
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt l e using 1
  · rfl
  · simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Function.comp_apply,
      mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.reCLM_apply,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem increasing (h : Column z u) (hz : z ∈ closedBall q 0.0001) :
    Monotone (cross u) := by
  apply monotone_of_deriv_nonneg (fun l => (h.flux_deriv l).differentiableAt)
  intro l
  rw [(h.flux_deriv l).deriv]
  have hp := coercive hz (Real.exp_pos l).le
  exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)

theorem regular (h : Column z u) (hz : z ∈ closedBall q 0.0001)
    (left : Tendsto (cross u) atBot (𝓝 0)) {l : ℝ}
    (live : ∃ r < l, u r ≠ 0) : 0 < cross u l := by
  have mono := h.increasing hz
  obtain ⟨r, hr, hu⟩ := live
  by_contra! hn
  have eq : cross u =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hr] with t ht
    apply le_antisymm ((mono (le_of_lt ht)).trans hn)
    apply le_of_tendsto left
    filter_upwards [eventually_le_atBot t] with s hs using mono hs
  have e := (h.flux_deriv r).deriv
  rw [eq.deriv_eq, deriv_const] at e
  have hp := coercive hz (Real.exp_pos r).le
  have hp' : 0 < (Q z (Real.exp r)).re := by linarith
  exact (add_pos_of_pos_of_nonneg (mul_pos hp' (pow_pos (norm_pos_iff.mpr hu) 2))
    (sq_nonneg ‖deriv u r‖)).ne e

theorem exterior (h : Column z u) (hz : z ∈ closedBall q 0.0001)
    (right : Tendsto (cross u) atTop (𝓝 0)) {l : ℝ}
    (live : ∃ r > l, u r ≠ 0) :
    u l ≠ 0 ∧ 0 < (-deriv u l / u l).re := by
  have mono := h.increasing hz
  have hn : cross u l < 0 := by
    obtain ⟨r, hr, hu⟩ := live
    by_contra! hp
    have eq : cross u =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hr] with t ht
      apply le_antisymm _ (hp.trans (mono (le_of_lt ht)))
      apply ge_of_tendsto right
      filter_upwards [eventually_ge_atTop t] with s hs using mono hs
    have e := (h.flux_deriv r).deriv
    rw [eq.deriv_eq, deriv_const] at e
    have hb := coercive hz (Real.exp_pos r).le
    have hp' : 0 < (Q z (Real.exp r)).re := by linarith
    exact (add_pos_of_pos_of_nonneg (mul_pos hp' (pow_pos (norm_pos_iff.mpr hu) 2))
      (sq_nonneg ‖deriv u r‖)).ne e
  have hu : u l ≠ 0 := by intro e; simp [cross, e] at hn
  refine ⟨hu, ?_⟩
  rw [Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr hu)
  simp only [cross, Complex.mul_re, Complex.conj_im, Complex.conj_re,
    Complex.neg_re, Complex.neg_im] at hn ⊢
  linarith

end Column

/-- Columns evaluated at one common logarithmic match coordinate. -/
structure Radial where
  l : ℝ
  E : ℂ → ℝ → ℂ
  R : ℂ → ℝ → ℂ
  U : ℂ → ℝ → ℂ
  regular : ∀ z ∈ ball q 0.0001, Column z (R z)
  tail : ∀ z ∈ ball q 0.0001, Column z (U z)
  left : ∀ z ∈ ball q 0.0001, Tendsto (cross (R z)) atBot (𝓝 0)
  right : ∀ z ∈ ball q 0.0001, Tendsto (cross (U z)) atTop (𝓝 0)
  inner_live : ∀ z ∈ ball q 0.0001, ∃ r < l, R z r ≠ 0
  outer_live : ∀ z ∈ ball q 0.0001, ∃ r > l, U z r ≠ 0
  values : ∀ v ∈ ({E, R, U} : Set (ℂ → ℝ → ℂ)),
    DifferentiableOn ℂ (fun z => v z l) (ball q 0.0001)
  slopes : ∀ v ∈ ({E, R, U} : Set (ℂ → ℝ → ℂ)),
    DifferentiableOn ℂ (fun z => deriv (v z) l) (ball q 0.0001)

def Radial.toMatch (r : Radial) : Match where
  E z := r.E z r.l
  R z := r.R z r.l
  JE z := deriv (r.E z) r.l
  JR z := deriv (r.R z) r.l
  f z := -deriv (r.U z) r.l / r.U z r.l
  dE := r.values _ (by simp)
  dR := r.values _ (by simp)
  dJE := r.slopes _ (by simp)
  dJR := r.slopes _ (by simp)
  df := (r.slopes r.U (by simp)).neg.div (r.values r.U (by simp)) fun z hz =>
    ((r.tail z hz).exterior (ball_subset_closedBall hz) (r.right z hz) (r.outer_live z hz)).1
  interior z hz :=
    (r.regular z hz).regular (ball_subset_closedBall hz) (r.left z hz) (r.inner_live z hz)
  exterior z hz :=
    ((r.tail z hz).exterior (ball_subset_closedBall hz) (r.right z hz) (r.outer_live z hz)).2.le

/-- The majorant uses y = exp(l/2). Its integral is the change of a
bounded rational function of y. -/
def budget (l : ℝ) := 96 * Real.exp (l/2) / (3 + Real.exp (l/2))

def density (l : ℝ) := 144 * Real.exp (l/2) / (3 + Real.exp (l/2))^2

theorem budget_deriv (l : ℝ) : HasDerivAt budget (density l) l := by
  have h := ((hasDerivAt_id' l).div_const 2).exp
  convert (h.const_mul 96).div (h.const_add 3) (by positivity) using 1
  · rfl
  unfold density
  ring

theorem budget_bounds (l : ℝ) : 0 ≤ budget l ∧ budget l ≤ 96 := by
  unfold budget
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- Squared static profile envelope on the ray with comparison length 8. -/
def envelope (l : ℝ) :=
  let y := Real.exp (l/2)
  1 / (y^3 * (1 + y^2/8)^3)

def F (l : ℝ) := (d * Real.exp l)^2/3 + 4*(d * Real.exp l)/9

theorem majorize (l : ℝ) (v : ℂ) (hv : ‖v‖ ^ 2 ≤ envelope l) :
    ‖F l * v‖^2 ≤ density l := by
  let y := Real.exp (l/2)
  have hy : 0 < y := Real.exp_pos _
  have hd : ‖d‖ = 1 := by
    have h : ‖d‖^2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply, d]
    nlinarith [norm_nonneg d]
  have ey : Real.exp l = y^2 := by
    unfold y
    rw [sq, ← Real.exp_add]
    ring_nf
  have hf : ‖F l‖ ≤ (8/3)*y^2*(1+y^2/8) := by
    unfold F
    refine (norm_add_le _ _).trans ?_
    rw [ey]
    norm_num [norm_div, norm_mul, norm_pow, hd, Complex.norm_real, Real.norm_of_nonneg hy.le]
    nlinarith [sq_nonneg y]
  rw [norm_mul, mul_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hf 2) hv (sq_nonneg _) (by positivity)).trans
  change _ * (1 / (y^3 * (1 + y^2/8)^3)) ≤ 144 * y / (3 + y)^2
  have e : ((8/3)*y^2*(1+y^2/8))^2 * (1 / (y^3 * (1 + y^2/8)^3)) =
      (64/9)*y/(1+y^2/8) := by field_simp; norm_num
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hy.le (sq_nonneg (y-3)), pow_pos hy 3]

/-- Subtracted solution w = v_z − v₀. -/
structure Difference (z : ℂ) where
  v : ℝ → ℂ
  w : ℝ → ℂ
  bound : ∀ l, ‖v l‖^2 ≤ envelope l
  first : Differentiable ℝ w
  second : ∀ l, HasDerivAt (deriv w) (Q z (Real.exp l) * w l + z * (F l * v l)) l
  left : Tendsto (cross w) atBot (𝓝 0)
  right : Tendsto (cross w) atTop (𝓝 0)

namespace Difference

variable {z : ℂ} (a : Difference z)

def source (l : ℝ) := z * (F l * a.v l)
def power (l : ℝ) := (Q z (Real.exp l)).re * ‖a.w l‖^2 + ‖deriv a.w l‖^2 +
  (a.source l * conj (a.w l)).re

theorem power_deriv (l : ℝ) : HasDerivAt (cross a.w) (a.power l) l := by
  have h := (a.first l).hasDerivAt
  have e := (a.second l).mul
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt l h)
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt l e using 1
  · rfl
  · simp only [power, source, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Function.comp_apply, add_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring

theorem pointwise (hz : z ∈ closedBall q 0.0001) (l : ℝ) :
    ‖a.source l * a.w l‖ ≤ a.power l + 5/2 * ‖z‖^2 * density l := by
  have hp := mul_le_mul_of_nonneg_right (coercive hz (Real.exp_pos l).le).le (sq_nonneg ‖a.w l‖)
  have hb : ‖a.source l‖^2 ≤ ‖z‖^2 * density l := by
    rw [source, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (majorize _ _ (a.bound l)) (sq_nonneg _)
  have hc := (abs_le.mp (Complex.abs_re_le_norm (a.source l * conj (a.w l)))).1
  rw [norm_mul, Complex.norm_conj] at hc
  rw [norm_mul, power]
  linarith [sq_nonneg (2 * ‖a.w l‖ - 5 * ‖a.source l‖), sq_nonneg ‖deriv a.w l‖]

end Difference

/-- A real derivative bound on a complex bilinear pairing. -/
structure Control (K : ℝ) (r : ℂ) where
  A : ℝ → ℝ
  p : ℝ → ℝ
  B : ℝ → ℂ
  g : ℝ → ℂ
  nonneg : 0 ≤ K
  rate : ∀ l, HasDerivAt A (p l) l
  pairing : ∀ l, HasDerivAt B (g l) l
  bound : ∀ l, ‖g l‖ ≤ p l + K * density l
  left : Tendsto A atBot (𝓝 0)
  right : Tendsto A atTop (𝓝 0)
  throat : Tendsto B atBot (𝓝 r)
  tail : Tendsto B atTop (𝓝 0)

namespace Control

variable {K : ℝ} {r : ℂ} (a : Control K r)

def balance (l : ℝ) := ‖r‖ * a.A l + (conj r * a.B l).re

theorem increasing :
    Monotone (fun l => a.balance l + ‖r‖ * K * budget l) := by
  have h (l : ℝ) : HasDerivAt (fun x => a.balance x + ‖r‖ * K * budget x)
      (‖r‖ * a.p l + (conj r * (a.g l)).re +
        ‖r‖ * K * density l) l := by
    exact (((a.rate l).const_mul ‖r‖).add
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt l ((a.pairing l).const_mul (conj r)))).add
        ((budget_deriv l).const_mul _)
  apply monotone_of_deriv_nonneg (fun l => (h l).differentiableAt)
  intro l
  rw [(h l).deriv]
  have e := (abs_le.mp (Complex.abs_re_le_norm (conj r * (a.g l)))).1
  rw [norm_mul, Complex.norm_conj] at e
  linarith [mul_le_mul_of_nonneg_left (a.bound l) (norm_nonneg r)]

include a in
theorem estimate : ‖r‖ ≤ 96 * K := by
  have ht : Tendsto a.balance atTop (𝓝 0) := by
    have h := (a.right.const_mul ‖r‖).add
      (Complex.continuous_re.continuousAt.tendsto.comp (a.tail.const_mul (conj r)))
    unfold balance
    simpa [Function.comp_def] using h
  have hl : Tendsto a.balance atBot (𝓝 (‖r‖^2)) := by
    have h := (a.left.const_mul ‖r‖).add
      (Complex.continuous_re.continuousAt.tendsto.comp (a.throat.const_mul (conj r)))
    unfold balance
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [Function.comp_def] using h
  have bound (l : ℝ) : a.balance l ≤ 0 + ‖r‖ * K * 96 := by
    apply ge_of_tendsto (ht.add_const _)
    filter_upwards [eventually_ge_atTop l] with t hlt
    have h := a.increasing hlt
    have e : 0 ≤ ‖r‖ * K := by have := a.nonneg; positivity
    exact (le_add_of_nonneg_right (mul_nonneg e (budget_bounds l).1)).trans
      (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (budget_bounds t).2 e)))
  have final := le_of_tendsto hl (Eventually.of_forall bound)
  by_contra! bad
  linarith [mul_pos (show 0 < ‖r‖ by linarith [a.nonneg])
    (sub_pos.mpr bad)]

end Control

def k (t : ℝ) := -3/4 - (3/2)*t/(8+t)

def barrier (t : ℝ) := k t ^ 2 - 12*t/(8+t)^2

set_option maxHeartbeats 2400000 in
-- Clear the rational barrier and expand the degree-fourteen comparison polynomial.
theorem compare_clear {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (8+t)^2 * ((num (d*t) - ((barrier t - 1/4 : ℝ) : ℂ) * den (d*t)) *
      conj (den (d*t))).re := by
  rw [sub_mul, mul_assoc, Complex.mul_conj]
  simp only [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold barrier k
  field_simp
  norm_num [num, den, d, pow_succ, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.normSq_apply]
  apply le_of_mul_le_mul_left _ (show 0 < (1+t)^4 by positivity)
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem compare_static {t : ℝ} (ht : 0 ≤ t) :
    barrier t ≤ (staticQ (d*t)).re := by
  have hd : den (d*t) ≠ 0 := by
    intro e
    have h := cleared ht
    simp [e] at h
  have h := nonneg_of_mul_nonneg_right (compare_clear ht) (show 0 < (8+t)^2 by positivity)
  rw [sub_mul, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul] at h
  rw [staticQ, Complex.add_re, Complex.div_re (num _), ← add_div, ← sub_le_iff_le_add']
  apply (le_div_iff₀ (Complex.normSq_pos.mpr hd)).2
  norm_num [Complex.mul_re] at h ⊢
  linarith

def residual (u : ℝ → ℂ) (l : ℝ) :=
  cross u l - k (Real.exp l) * square u l

theorem square_rate {u : ℝ → ℂ} (hu : Column 0 u) (l : ℝ) :
    HasDerivAt (square u) (2 * cross u l) l := by
  have h := (hu.first l).hasDerivAt
  have e := h.mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt l h)
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt l e using 1
  · funext x
    change ‖u x‖ ^ 2 = (u x * conj (u x)).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · change _ = (deriv u l * conj (u l) + u l * conj (deriv u l)).re
    simp only [cross, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

theorem k_rate (l : ℝ) :
    HasDerivAt (fun r => k (Real.exp r)) (-12*Real.exp l/(8+Real.exp l)^2) l := by
  have h := Real.hasDerivAt_exp l
  convert (((h.const_mul (3/2)).div (h.const_add 8) (by positivity)).const_sub (-3/4)) using 1
  · rfl
  · ring

theorem envelope_rate (l : ℝ) :
    HasDerivAt envelope (2 * k (Real.exp l) * envelope l) l := by
  have h := ((hasDerivAt_id' l).div_const 2).exp
  have p := (h.pow 3).mul ((((h.pow 2).div_const 8).const_add 1).pow 3)
  convert (hasDerivAt_const l (1 : ℝ)).div p (by
    simp only [Pi.mul_apply, Pi.pow_apply]; positivity) using 1
  · rfl
  · unfold envelope k
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [show Real.exp l = Real.exp (l / 2)^2 by rw [sq, ← Real.exp_add]; ring_nf]
    field_simp
    ring

theorem residual_mono {u : ℝ → ℂ} (hu : Column 0 u) : Monotone (residual u) := by
  have h (l : ℝ) := (hu.flux_deriv l).sub ((k_rate l).mul (square_rate hu l))
  apply monotone_of_deriv_nonneg (fun l => (h l).differentiableAt)
  intro l
  rw [(h l).deriv]
  have e := mul_le_mul_of_nonneg_right (compare_static (Real.exp_pos l).le) (sq_nonneg ‖u l‖)
  have hp := sq_nonneg ‖deriv u l - (k (Real.exp l) : ℂ) * u l‖
  simp only [barrier, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im] at hp e
  simp only [Q, zero_mul, add_zero, square, cross, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.mul_re, Complex.conj_im, Complex.conj_re]
  rw [neg_mul, neg_div]
  linarith

theorem comparison {u : ℝ → ℂ} (hu : Column 0 u)
    (left : Tendsto (fun l => square u l / envelope l) atBot (𝓝 1))
    (right : Tendsto (residual u) atTop (𝓝 0)) (l : ℝ) : ‖u l‖^2 ≤ envelope l := by
  have pos (x : ℝ) : 0 < envelope x := by unfold envelope; positivity
  have h (x : ℝ) := (square_rate hu x).div (envelope_rate x) (pos x).ne'
  have mono : Antitone (fun x => square u x / envelope x) := by
    apply antitone_of_deriv_nonpos (fun x => (h x).differentiableAt)
    intro x
    rw [(h x).deriv]
    have he : residual u x ≤ 0 := by
      apply ge_of_tendsto right
      filter_upwards [eventually_ge_atTop x] with t ht using residual_mono hu ht
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    unfold residual at he
    linarith [mul_nonpos_of_nonpos_of_nonneg he (pos x).le]
  apply (div_le_one (pos l)).mp
  apply ge_of_tendsto left
  filter_upwards [eventually_le_atBot l] with s hs using mono hs

def W (u v : ℝ → ℂ) (l : ℝ) := deriv u l * v l - u l * deriv v l

structure Profile (v : ℝ → ℂ) : Prop where
  mode : Column 0 v
  normalized : Tendsto (fun l => square v l / envelope l) atBot (𝓝 1)
  terminal : Tendsto (residual v) atTop (𝓝 0)

/-- The finite term uses one common divergent factor T for every z. -/
structure Response (v T : ℝ → ℂ) (z m : ℂ) where
  u : ℝ → ℂ
  mode : Column z u
  left : Tendsto (cross (u - v)) atBot (𝓝 0)
  right : Tendsto (cross (u - v)) atTop (𝓝 0)
  throat : Tendsto (fun l => W u v l - z*T l) atBot (𝓝 m)
  tail : Tendsto (W u v) atTop (𝓝 0)

namespace Response

variable {v T : ℝ → ℂ} {z m n : ℂ} (a : Response v T z m)

include a in
def difference (h : Profile v) : Difference z where
  v := v
  w := a.u - v
  bound := comparison h.mode h.normalized h.terminal
  first := a.mode.first.sub h.mode.first
  second l := by
    have he : deriv (a.u - v) = deriv a.u - deriv v := by
      funext x
      exact deriv_sub (a.mode.first x) (h.mode.first x)
    rw [he]
    convert (a.mode.second l).sub (h.mode.second l) using 1
    simp only [Pi.sub_apply, Q, F]
    ring
  left := a.left
  right := a.right

theorem wronskian (h : Profile v) (l : ℝ) :
    HasDerivAt (W a.u v) (z * (F l * v l) * a.u l) l := by
  have e := ((a.mode.second l).mul (h.mode.first l).hasDerivAt).sub
    ((a.mode.first l).hasDerivAt.mul (h.mode.second l))
  convert e using 1
  · rfl
  simp only [Q, F]
  ring

theorem center_ne : q ≠ 0 := by
  intro e
  have eq := congrArg Complex.re e
  norm_num [q] at eq

include a in
theorem two_point (b : Response v T q n) (h : Profile v) (hz : z ∈ closedBall q 0.0001) :
    ‖m - z/q*n‖ ≤ 96 * (5/2 * ‖z‖^2 + ‖z/q‖ * (5/2 * ‖q‖^2)) := by
  let x := a.difference h
  let y := b.difference h
  let c := z/q
  have hc : c*q = z := div_mul_cancel₀ z center_ne
  have hq : q ∈ closedBall q 0.0001 := mem_closedBall_self (by norm_num)
  apply Control.estimate
  refine {
    A := fun l => cross x.w l + ‖c‖ * cross y.w l
    p := fun l => x.power l + ‖c‖ * y.power l
    B := fun l => W a.u v l - c * W b.u v l
    g := fun l => x.source l * x.w l - c * (y.source l * y.w l)
    nonneg := by positivity
    rate := fun l => (x.power_deriv l).add ((y.power_deriv l).const_mul ‖c‖)
    pairing := ?_
    bound := ?_
    left := by simpa using x.left.add (y.left.const_mul ‖c‖)
    right := by simpa using x.right.add (y.right.const_mul ‖c‖)
    throat := ?_
    tail := by simpa using a.tail.sub (b.tail.const_mul c) }
  · intro l
    convert (a.wronskian h l).sub ((b.wronskian h l).const_mul c) using 1
    simp only [x, y, difference, Difference.source, Pi.sub_apply]
    linear_combination F l * v l ^ 2 * hc
  · intro l
    apply (norm_sub_le _ _).trans
    rw [norm_mul c]
    linarith [x.pointwise hz l, mul_le_mul_of_nonneg_left (y.pointwise hq l) (norm_nonneg c)]
  · have e := a.throat.sub (b.throat.const_mul c)
    refine e.congr (fun l => ?_)
    linear_combination T l * hc

end Response
theorem two_point_bound {z : ℂ} (hz : z ∈ ball q 0.0001) :
    96 * (5/2 * ‖z‖^2 + ‖z/q‖ * (5/2 * ‖q‖^2)) ≤ 0.004 := by
  have hq : ‖q‖ ≤ 0.001119 := by
    apply (Complex.norm_le_abs_re_add_abs_im q).trans
    norm_num [q]
  have h : ‖z‖ ≤ 0.001219 := by
    rw [mem_ball, dist_eq_norm] at hz
    linarith [norm_sub_norm_le z q]
  have he : ‖z/q‖ * (5/2 * ‖q‖^2) = 5/2 * ‖z‖ * ‖q‖ := by
    have hp := norm_pos_iff.mpr Response.center_ne
    rw [norm_div]
    field_simp
  rw [he]
  nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_left hq (norm_nonneg z)]

def Radial.model (p : Radial) {v T : ℝ → ℂ} (h : Profile v) (a : ℂ)
    (family : ∀ z ∈ ball q 0.0001, Response v T z (p.toMatch.impedance z - a)) :
    LocalModel p.toMatch.impedance where
  a := a
  b := (p.toMatch.impedance q - a)/q
  analytic := p.toMatch.analytic
  remainder z hz := by
    have e := (family z hz).two_point (family q (mem_ball_self (by norm_num))) h
      (ball_subset_closedBall hz)
    convert e.trans (two_point_bound hz) using 2
    ring

theorem reversed_sign : ¬ 0 < (-q*d^2).re := by
  norm_num [q, d, sq, Complex.mul_re, Complex.mul_im]

/-- Common leading scale S and inverse square root D. The shifted
derivative has a singular part and a finite regular coefficient. -/
structure Expansion (S D u : ℝ → ℂ) (z m : ℂ) : Prop where
  unit : Tendsto (fun l => S l * u l) atBot (𝓝 1)
  rate : Tendsto (fun l => D l * (S l * u l - 1)) atBot (𝓝 0)
  slope : Tendsto (fun l => (deriv u l + 3/4 * u l) / S l - correction z * D l)
    atBot (𝓝 m)

theorem Expansion.product {S D u v : ℝ → ℂ} {z m w n : ℂ}
    (hs : ∀ l, S l ≠ 0) (e : Expansion S D u z m) (f : Expansion S D v w n) :
    Tendsto (fun l => (deriv u l + 3/4 * u l) * v l - correction z * D l) atBot (𝓝 m) := by
  have h := (e.slope.mul f.unit).add (f.rate.const_mul (correction z))
  rw [mul_one, mul_zero, add_zero] at h
  refine h.congr fun l => ?_
  have hl := hs l
  field_simp
  ring

theorem Expansion.finite_part {S D u v : ℝ → ℂ} {z m a : ℂ}
    (hs : ∀ l, S l ≠ 0) (e : Expansion S D u z m) (f : Expansion S D v 0 a) :
    Tendsto (fun l => W u v l - z * (-8/9 * D l)) atBot (𝓝 (m-a)) := by
  refine ((e.product hs f).sub (f.product hs e)).congr fun l => ?_
  unfold W correction
  ring

/-- The regular coefficient is 2m/3 in the scaled even plus regular
basis. Value and slope matching refer to the same dynamical solution. -/
structure Joined (p : Radial) (S D v : ℝ → ℂ) (z : ℂ) where
  u : ℝ → ℂ
  m : ℂ
  mode : Column z u
  start : Expansion S D u z m
  left : Tendsto (cross (u - v)) atBot (𝓝 0)
  decay : Tendsto u atTop (𝓝 0)
  decay' : Tendsto (deriv u) atTop (𝓝 0)
  value : u p.l = p.E z p.l + 2*m/3 * p.R z p.l
  slope : deriv u p.l = deriv (p.E z) p.l + 2*m/3 * deriv (p.R z) p.l
  line : deriv u p.l * p.U z p.l = u p.l * deriv (p.U z) p.l

theorem Joined.coefficient {p : Radial} {S D v : ℝ → ℂ} {z : ℂ}
    (j : Joined p S D v z) (hz : z ∈ ball q 0.0001) :
    j.m = p.toMatch.impedance z := by
  have h := ((p.tail z hz).exterior (ball_subset_closedBall hz)
    (p.right z hz) (p.outer_live z hz)).1
  have hd := p.toMatch.separated hz
  rw [Match.impedance, eq_div_iff (mul_ne_zero (by norm_num) hd)]
  have e := j.line
  rw [j.value, j.slope] at e
  simp only [Match.numerator, Match.denominator, Radial.toMatch]
  field_simp
  linear_combination 3 * e

def Joined.response {p : Radial} {S D v : ℝ → ℂ} {z a : ℂ}
    (j : Joined p S D v z) (hz : z ∈ ball q 0.0001) (hs : ∀ l, S l ≠ 0)
    (h : Profile v) (e : Expansion S D v 0 a) (hv : Tendsto v atTop (𝓝 0))
    (hd : Tendsto (deriv v) atTop (𝓝 0)) :
    Response v (fun l => -8/9 * D l) z (p.toMatch.impedance z - a) where
  u := j.u
  mode := j.mode
  left := j.left
  right := by
    have hr : Tendsto (deriv (j.u - v)) atTop (𝓝 0) := by
      have eq : deriv (j.u - v) = deriv j.u - deriv v :=
        funext fun l => deriv_sub (j.mode.first l) (h.mode.first l)
      rw [eq]
      have ht := j.decay'.sub hd
      rw [sub_zero] at ht
      exact ht
    have hh := hr.mul (Complex.continuous_conj.continuousAt.tendsto.comp (j.decay.sub hv))
    rw [zero_mul] at hh
    exact Complex.continuous_re.continuousAt.tendsto.comp hh
  throat := by rw [← j.coefficient hz]; exact j.start.finite_part hs e
  tail := by
    have ht := (j.decay'.mul hv).sub (j.decay.mul hd)
    rw [zero_mul, sub_zero] at ht
    exact ht

/-- Proportional Cauchy data propagate on every compact forward
interval by the homogeneous Gronwall estimate. -/
theorem propagate {P u v : ℝ → ℂ} {c : ℂ} {a b : ℝ} (hb : a ≤ b)
    (cont : ContinuousOn P (Icc a b))
    (hu : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ Icc a b, DifferentiableAt ℝ v x)
    (du : ∀ x ∈ Icc a b, HasDerivAt (deriv u) (P x * u x) x)
    (dv : ∀ x ∈ Icc a b, HasDerivAt (deriv v) (P x * v x) x)
    (h0 : u a = c * v a) (h1 : deriv u a = c * deriv v a) :
    u b = c * v b ∧ deriv u b = c * deriv v b := by
  let f (x : ℝ) := (u x - c * v x, deriv u x - c * deriv v x)
  let g (x : ℝ) := ((f x).2, P x * (f x).1)
  have diff (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt f (g x) x := by
    apply HasDerivAt.prodMk
    · exact (hu x hx).hasDerivAt.sub ((hv x hx).hasDerivAt.const_mul c)
    · convert (du x hx).sub ((dv x hx).const_mul c) using 1
      dsimp [g, f]
      ring
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image cont.norm
  have bound (x : ℝ) (hx : x ∈ Ico a b) : ‖g x‖ ≤ max 1 K * ‖f x‖ + 0 := by
    rw [add_zero, Prod.norm_def]
    have hP : ‖P x‖ ≤ K := hK (mem_image_of_mem _ (Ico_subset_Icc_self hx))
    apply max_le
    · exact (norm_snd_le (f x)).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · change ‖P x * (f x).1‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hP.trans (le_max_right _ _)) (norm_fst_le _)
        (norm_nonneg _) (le_max_of_le_left zero_le_one)
  have initial : ‖f a‖ ≤ 0 := by simp [f, h0, h1]
  have hr := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := g)
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => (diff x (Ico_subset_Icc_self hx)).hasDerivWithinAt) initial bound b
    (show b ∈ Icc a b from ⟨hb, le_rfl⟩)
  rw [gronwallBound_ε0, zero_mul] at hr
  have eq := norm_le_zero_iff.mp hr
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst eq), sub_eq_zero.mp (congrArg Prod.snd eq)⟩

/-- Logarithmic contour with constant complex velocity h. -/
def arcQ (z h : ℂ) (l t : ℝ) :=
  let x := d * Real.exp l * Complex.exp (h*t)
  h^2 * (staticQ x + z * (x^2/3 + 4*x/9))

/-- The scaled column solves the angular equation. At the positive
radius x the unscaled solution is √x times its endpoint value. -/
structure Arc (z h : ℂ) (l x : ℝ) (rot phys : ℝ → ℂ) where
  y : ℝ → ℂ
  first : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ y t
  second : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (deriv y) (arcQ z h l t * y t) t
  start : y 0 = rot l
  start' : deriv y 0 = h * deriv rot l
  finish : phys x = Real.sqrt x * y 1
  finish' : deriv phys x = (deriv y 1 / h + y 1 / 2) / Real.sqrt x

theorem Arc.transport {z h c : ℂ} {l x : ℝ} {e u v w : ℝ → ℂ}
    (a : Arc z h l x e v) (b : Arc z h l x u w)
    (cont : ContinuousOn (arcQ z h l) (Icc (0 : ℝ) 1))
    (value : e l = c * u l) (slope : deriv e l = c * deriv u l) :
    v x = c * w x ∧ deriv v x = c * deriv w x := by
  have hv : a.y 0 = c * b.y 0 := by rw [a.start, b.start, value]
  have hd : deriv a.y 0 = c * deriv b.y 0 := by rw [a.start', b.start', slope]; ring
  obtain ⟨hy, hy'⟩ := propagate zero_le_one cont a.first b.first a.second b.second hv hd
  rw [a.finish, b.finish, a.finish', b.finish', hy, hy']
  constructor <;> ring

/-- Both columns continue along the same logarithmic contour. -/
structure Transfer (p : Radial) (z : ℂ) where
  x : ℝ
  pos : 0 < x
  h : ℂ
  nonzero : h ≠ 0
  endpoint : d * Real.exp p.l * Complex.exp h = x
  cont : ContinuousOn (arcQ z h p.l) (Icc (0 : ℝ) 1)
  even : ℝ → ℂ
  out : ℝ → ℂ
  inner : Mode potential z even
  outer : Mode potential z out
  lead : Tendsto (amplitude even) (𝓝[>] 0) (𝓝 1)
  rate : Tendsto (fun x => (amplitude even x - 1) / (Real.sqrt x : ℂ)) (𝓝[>] 0) (𝓝 0)
  slope : Tendsto (fun x => (PhysicalCount.slope even x - correction z) / (Real.sqrt x : ℂ))
    (𝓝[>] 0) (𝓝 0)
  tail : Tendsto out atTop (𝓝 0)
  tail' : Tendsto (deriv out) atTop (𝓝 0)
  innerData : Arc z h p.l x (p.E z) even
  outerData : Arc z h p.l x (p.U z) out

theorem Transfer.connection {p : Radial} {z : ℂ} (j : Transfer p z)
    (hz : z ∈ closedBall q radius) (he : p.toMatch.impedance z = 0) : physical z := by
  have hb : z ∈ ball q 0.0001 := closedBall_subset_ball (by norm_num [radius]) hz
  have hd := p.toMatch.separated hb
  have hn := (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right
    (mul_ne_zero (by norm_num) hd))).resolve_left (by norm_num)
  have h := ((p.tail z hb).exterior (ball_subset_closedBall hb)
    (p.right z hb) (p.outer_live z hb)).1
  let c := p.E z p.l / p.U z p.l
  have e : (p.E z p.l, deriv (p.E z) p.l) = c • (p.U z p.l, deriv (p.U z) p.l) := by
    apply Prod.ext
    · exact (div_mul_cancel₀ _ h).symm
    · change deriv (p.E z) p.l = c * deriv (p.U z) p.l
      simp only [Match.numerator, Radial.toMatch] at hn
      unfold c
      field_simp at hn ⊢
      linear_combination hn
  have eq := j.innerData.transport (c := c) j.outerData j.cont
    (congrArg Prod.fst e) (congrArg Prod.snd e)
  have ht (b : ℝ) (hb : j.x ≤ b) :
      j.even b = c * j.out b ∧ deriv j.even b = c * deriv j.out b := by
    have hp (x : ℝ) (hx : x ∈ Icc j.x b) : 0 < x := j.pos.trans_le hx.1
    refine propagate (P := fun x => (potential x : ℂ) + z * weight x) hb ?_
      (fun x hx => j.inner.first x (hp x hx)) (fun x hx => j.outer.first x (hp x hx))
      (fun x hx => j.inner.second x (hp x hx)) (fun x hx => j.outer.second x (hp x hx))
      eq.1 eq.2
    intro x hx
    have pos := hp x hx
    apply ContinuousAt.continuousWithinAt
    unfold potential weight
    fun_prop (disch := positivity)
  refine ⟨j.even, j.inner, j.lead, j.rate, j.slope, ?_, ?_⟩
  · have hv := j.tail.const_mul c
    rw [mul_zero] at hv
    apply hv.congr'
    filter_upwards [eventually_ge_atTop j.x] with b hb using (ht b hb).1.symm
  · have hv := j.tail'.const_mul c
    rw [mul_zero] at hv
    apply hv.congr'
    filter_upwards [eventually_ge_atTop j.x] with b hb using (ht b hb).2.symm

theorem continuous_Q (z : ℂ) : Continuous (fun l => Q z (Real.exp l)) := by
  have h (l : ℝ) : den (d * Real.exp l) ≠ 0 := by
    intro e
    have hn := cleared (Real.exp_pos l).le
    rw [e] at hn
    simp at hn
  unfold Q staticQ num
  have hd : Continuous (fun l => den (d * Real.exp l)) := by unfold den; fun_prop
  fun_prop (disch := exact h)

/-- The regular scale fixes its shifted slope at 3/2. The even
column has zero regular coefficient. Both use the same throat scales. -/
structure Basis (p : Radial) (S D v : ℝ → ℂ) (z : ℂ) : Prop where
  even : Column z (p.E z)
  start : Expansion S D (p.E z) z 0
  regular_unit : Tendsto (fun l => S l * p.R z l) atBot (𝓝 0)
  regular_rate : Tendsto (fun l => D l * (S l * p.R z l)) atBot (𝓝 0)
  regular_slope : Tendsto (fun l => (deriv (p.R z) l + 3/4 * p.R z l) / S l)
    atBot (𝓝 (3/2))
  value : Tendsto (p.E z - v) atBot (𝓝 0)
  slope : Tendsto (deriv (p.E z) - deriv v) atBot (𝓝 0)
  reg : Tendsto (p.R z) atBot (𝓝 0)
  reg' : Tendsto (deriv (p.R z)) atBot (𝓝 0)
  out : Tendsto (p.U z) atTop (𝓝 0)
  out' : Tendsto (deriv (p.U z)) atTop (𝓝 0)

def Basis.join {p : Radial} {S D v : ℝ → ℂ} {z : ℂ}
    (b : Basis p S D v z) (h : Profile v) (hz : z ∈ ball q 0.0001) :
    Joined p S D v z := by
  let m := p.toMatch.impedance z
  let c := 2*m/3
  let u (l : ℝ) := p.E z l + c * p.R z l
  have r := p.regular z hz
  have o := p.tail z hz
  have d1 (l : ℝ) := (b.even.first l).hasDerivAt.add ((r.first l).hasDerivAt.const_mul c)
  have du : deriv u = fun l => deriv (p.E z) l + c * deriv (p.R z) l :=
    funext fun l => (d1 l).deriv
  have col : Column z u := by
    refine ⟨fun l => (d1 l).differentiableAt, fun l => ?_⟩
    rw [du]
    convert (b.even.second l).add ((r.second l).const_mul c) using 1
    unfold u
    ring
  have hn := ((o.exterior (ball_subset_closedBall hz)
    (p.right z hz) (p.outer_live z hz))).1
  have line : deriv u p.l * p.U z p.l = u p.l * deriv (p.U z) p.l := by
    have hd := p.toMatch.separated hz
    have he : p.toMatch.numerator z + c * p.toMatch.denominator z = 0 := by
      unfold c m Match.impedance
      field_simp
      ring
    simp only [Match.numerator, Match.denominator, Radial.toMatch] at he
    rw [du]
    unfold u
    field_simp at he
    linear_combination he
  let k₀ := u p.l / p.U z p.l
  have same (t : ℝ) (ht : p.l ≤ t) :
      u t = k₀ * p.U z t ∧ deriv u t = k₀ * deriv (p.U z) t := by
    refine propagate ht (continuous_Q z).continuousOn
      (fun x _ => col.first x) (fun x _ => o.first x)
      (fun x _ => col.second x) (fun x _ => o.second x)
      (div_mul_cancel₀ _ hn).symm ?_
    unfold k₀
    field_simp
    exact line
  refine ⟨u, m, col, ?_, ?_, ?_, ?_, rfl, congrFun du p.l, line⟩
  · constructor
    · have ht := b.start.unit.add (b.regular_unit.const_mul c)
      rw [mul_zero, add_zero] at ht
      refine ht.congr fun l => ?_
      unfold u
      ring
    · have ht := b.start.rate.add (b.regular_rate.const_mul c)
      rw [mul_zero, add_zero] at ht
      refine ht.congr fun l => ?_
      unfold u
      ring
    · have ht := b.start.slope.add (b.regular_slope.const_mul c)
      rw [show (0 : ℂ) + c * (3/2) = m by unfold c; ring] at ht
      refine ht.congr fun l => ?_
      rw [du]
      unfold u
      ring
  · have hu := b.value.add (b.reg.const_mul c)
    have hv := b.slope.add (b.reg'.const_mul c)
    rw [mul_zero, add_zero] at hu hv
    have hx := hv.mul (Complex.continuous_conj.continuousAt.tendsto.comp hu)
    rw [zero_mul] at hx
    have eq : Tendsto (fun l => deriv (u-v) l * conj ((u-v) l)) atBot (𝓝 0) := by
      refine hx.congr fun l => ?_
      rw [deriv_sub (col.first l) (h.mode.first l), du]
      simp only [Pi.sub_apply, Function.comp_apply, u]
      ring_nf
    exact Complex.continuous_re.continuousAt.tendsto.comp eq
  · have ht := b.out.const_mul k₀
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop p.l] with t hlt using (same t hlt).1.symm
  · have ht := b.out'.const_mul k₀
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop p.l] with t hlt using (same t hlt).2.symm

theorem spectrum (p : Radial) {S D v : ℝ → ℂ} {a : ℂ}
    (hs : ∀ l, S l ≠ 0) (h : Profile v) (e : Expansion S D v 0 a)
    (hv : Tendsto v atTop (𝓝 0)) (hd : Tendsto (deriv v) atTop (𝓝 0))
    (basis : ∀ z ∈ ball q 0.0001, Basis p S D v z)
    (data : Samples p.toMatch.impedance)
    (transfer : ∀ z ∈ closedBall q radius, p.toMatch.impedance z = 0 → Transfer p z) :
    ∃ z ∈ closedBall q radius, 0 < z.im ∧ physical z ∧ physical (conj z) ∧
      (∀ s : ℝ, ¬ physical ((s : ℂ) ^ 2)) ∧
      ∀ w : ℂ, w.im ≠ 0 → physical w → w = z ∨ w = conj z := by
  have model := p.model h a fun z hz => ((basis z hz).join h hz).response hz hs h e hv hd
  obtain ⟨z, hdisk, hz, hp, hc, pair⟩ := conjugate_pair model data
    (fun z hz zero => (transfer z hz zero).connection hz zero)
  exact ⟨z, hdisk, hz, hp, hc, no_real_rate hz hp, pair⟩

end
end GororobaMath.Cataldo.PhysicalCount.RayEnergy
