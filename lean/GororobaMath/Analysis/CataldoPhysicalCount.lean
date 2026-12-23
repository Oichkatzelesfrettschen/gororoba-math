/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The physical even-mode count at stiffness 105/32

The two point bounds concern the outgoing impedance. The analytic remainder
and the boundary form are independent inputs. All coordinates are exact
decimals in squared frequency.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped NNReal ComplexConjugate

namespace GororobaMath.Cataldo.PhysicalCount

noncomputable section

def q : ℂ := ⟨-0.00111833070853, 0.000000000627441⟩
def step : ℝ := 0.00000000001
def radius : ℝ := 0.00000000000001

def box : Set ℂ := {z |
  -0.002118173327229072 < z.re ∧ z.re < -0.00011817332722907181 ∧
  0.00000000006272122110468871 < z.im ∧ z.im < 0.001000000627212211}

theorem location : closedBall q radius ⊆ box := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hz)
  simp only [Complex.sub_re, Complex.sub_im, q, radius] at hr hi
  unfold box
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Data at two points. The second inequality avoids division by a small step. -/
structure Samples (M : ℂ → ℂ) : Prop where
  residual : ‖M q‖ ≤ 7 / 10 ^ 15
  difference : ‖M (q + step) - M q - 2 * (step : ℂ)‖ ≤ step / 20

/-- Subtracting the unknown affine part removes it from the curvature estimate. -/
structure LocalModel (M : ℂ → ℂ) where
  a : ℂ
  b : ℂ
  analytic : DifferentiableOn ℂ M (ball q 0.0001)
  remainder : ∀ z ∈ ball q 0.0001, ‖M z - b * z - a‖ ≤ 0.004

variable {M : ℂ → ℂ}

namespace LocalModel

variable (h : LocalModel M)

def error (z : ℂ) := M z - h.b * z - h.a

theorem error_diff : DifferentiableOn ℂ h.error (ball q 0.0001) := by
  unfold error
  have hd := h.analytic
  fun_prop

private theorem near : closedBall q step ⊆ ball q 0.0001 :=
  closedBall_subset_ball (by norm_num [step])

theorem curvature {x : ℂ} (hx : x ∈ closedBall q step) :
    ‖deriv (deriv h.error) x‖ ≤ 3200000 := by
  have sub : closedBall x 0.00005 ⊆ ball q 0.0001 := by
    intro y hy
    rw [mem_closedBall] at hy hx
    rw [mem_ball]
    unfold step at hx
    linarith [dist_triangle y x q]
  have estimate := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by norm_num : (0 : ℝ) < 0.00005) (h.error_diff.diffContOnCl_ball sub)
    (fun y hy => h.remainder y (sub (sphere_subset_closedBall hy)))
  norm_num [iteratedDeriv_succ, Nat.factorial] at estimate
  exact estimate

theorem deriv_error {x : ℂ} (hx : x ∈ closedBall q step) :
    deriv h.error x = deriv M x - h.b := by
  have d := (h.analytic.differentiableAt (isOpen_ball.mem_nhds (near hx))).hasDerivAt
  unfold error
  have e := ((d.sub ((hasDerivAt_id' x).const_mul h.b)).sub_const h.a).deriv
  rw [mul_one] at e
  exact e

include h in
theorem drift {x y : ℂ} (hx : x ∈ closedBall q step) (hy : y ∈ closedBall q step) :
    ‖deriv M y - deriv M x‖ ≤ 1 / 1000 := by
  have hv := (convex_closedBall q step).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (h.error_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (near hz))) (fun _ hz => h.curvature hz) hx hy
  rw [h.deriv_error hy, h.deriv_error hx, sub_sub_sub_cancel_right, ← dist_eq_norm y x] at hv
  rw [mem_closedBall] at hx hy
  rw [dist_comm] at hx
  unfold step at hx hy
  linarith [dist_triangle y q x]

include h in
theorem derivative_bound (data : Samples M) {x : ℂ} (hx : x ∈ closedBall q step) :
    ‖deriv M x - 2‖ ≤ 1 / 10 := by
  have hp : 0 < step := by norm_num [step]
  have hq : q ∈ closedBall q step := mem_closedBall_self hp.le
  have ht : q + (step : ℂ) ∈ closedBall q step := by
    simp [mem_closedBall, dist_eq_norm, abs_of_pos hp]
  have hd (z : ℂ) (hz : z ∈ closedBall q step) :
      HasDerivWithinAt (fun u => M u - deriv M x * u) (deriv M z - deriv M x)
        (closedBall q step) z := by
    have d := (h.analytic.differentiableAt (isOpen_ball.mem_nhds (near hz))).hasDerivAt
    have e := (d.sub ((hasDerivAt_id' z).const_mul (deriv M x))).hasDerivWithinAt
      (s := closedBall q step)
    rw [mul_one] at e
    exact e
  have hv := (convex_closedBall q step).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun _ hz => h.drift hx hz) hq ht
  have he : (deriv M x - 2) * (step : ℂ) =
      (M (q + step) - M q - 2 * (step : ℂ)) -
      (M (q + step) - deriv M x * (q + step) - (M q - deriv M x * q)) := by ring
  have hn := (norm_sub_le _ _).trans (add_le_add data.difference hv)
  rw [← he, norm_mul, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp] at hn
  apply le_of_mul_le_mul_right _ hp
  linarith

private theorem small : closedBall q radius ⊆ closedBall q step :=
  closedBall_subset_closedBall (by norm_num [radius, step])

def update (M : ℂ → ℂ) (z : ℂ) := z - M z / 2

include h in
theorem lip (data : Samples M) :
    LipschitzOnWith (1 / 2 : ℝ≥0) (update M) (closedBall q radius) := by
  have hd (x : ℂ) (hx : x ∈ closedBall q radius) :
      HasDerivWithinAt (update M) (1 - deriv M x / 2) (closedBall q radius) x :=
    ((hasDerivAt_id' x).sub
      ((h.analytic.differentiableAt (isOpen_ball.mem_nhds (near (small hx)))).hasDerivAt.div_const
        2)).hasDerivWithinAt
  apply (convex_closedBall q radius).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hd
  intro x hx
  change ‖1 - deriv M x / 2‖ ≤ ((1 / 2 : ℝ≥0) : ℝ)
  rw [show 1 - deriv M x / 2 = -(deriv M x - 2) / 2 by ring, norm_div, norm_neg]
  norm_num
  linarith [h.derivative_bound data (small hx)]

include h in
theorem root (data : Samples M) :
    ∃ z ∈ closedBall q radius, M z = 0 ∧ analyticOrderAt M z = 1 := by
  have hr : 0 < radius := by norm_num [radius]
  have hq : q ∈ closedBall q radius := mem_closedBall_self hr.le
  have hl := h.lip data
  have maps : MapsTo (update M) (closedBall q radius) (closedBall q radius) := by
    intro x hx
    have hm := hl.dist_le_mul x hx q hq
    have hc : dist (update M q) q = ‖M q‖ / 2 := by
      rw [dist_eq_norm, update, sub_right_comm, sub_self, zero_sub, norm_neg, norm_div]
      norm_num
    rw [mem_closedBall] at hx ⊢
    norm_num at hm
    unfold radius at hx ⊢
    linarith [dist_triangle (update M x) (update M q) q, data.residual]
  have hc : ContractingWith (1 / 2 : ℝ≥0) (maps.restrict _ _ _) :=
    ⟨by norm_num, fun x y => hl x.2 y.2⟩
  obtain ⟨z, hz, he, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps hc hq (edist_ne_top _ _)
  have zero : M z = 0 := by simpa [Function.IsFixedPt, update] using he
  refine ⟨z, hz, zero, ?_⟩
  have ha := h.analytic.analyticAt (isOpen_ball.mem_nhds (near (small hz)))
  apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero zero
  intro bad
  have hb := h.derivative_bound data (small hz)
  rw [bad] at hb
  norm_num at hb

end LocalModel

/-- Spectral coefficient of gororoba-quantum `impedance.py`.`equation` after division by x². -/
def weight (x : ℝ) := (3*x + 4) / (9*x)

theorem positive {x : ℝ} (hx : 0 < x) : 0 < weight x := by
  unfold weight
  positivity

def flux (u v : ℝ → ℂ) (z w : ℂ) (x : ℝ) :=
  (u x * conj (deriv v x) - deriv u x * conj (v x)) / (conj w - z)

structure Mode (V : ℝ → ℝ) (z : ℂ) (u : ℝ → ℂ) : Prop where
  first : ∀ x > 0, DifferentiableAt ℝ u x
  second : ∀ x > 0, HasDerivAt (deriv u) ((V x + z * weight x) * u x) x

variable {V : ℝ → ℝ} {u v : ℝ → ℂ} {z w : ℂ}

theorem green_separated (hu : Mode V z u) (hv : Mode V w v)
    (hn : conj w - z ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (flux u v z w) ((weight x : ℂ) * u x * conj (v x)) x := by
  have cv := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hv.first x hx).hasDerivAt
  have cd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hv.second x hx)
  have e := ((((hu.first x hx).hasDerivAt.mul cd).sub
    ((hu.second x hx).mul cv))).div_const (conj w - z)
  convert e using 1
  · rfl
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Function.comp_apply,
    map_mul, map_add, Complex.conj_ofReal]
  field_simp
  ring

theorem green (hu : Mode V z u) (hv : Mode V w v) (hz : 0 < z.im) (hw : 0 < w.im)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (flux u v z w) ((weight x : ℂ) * u x * conj (v x)) x := by
  have hn : conj w - z ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  exact green_separated hu hv hn hx

def balance (u v : ℝ → ℂ) (z w : ℂ) (x : ℝ) :=
  (flux u u z z x - flux u v z w x - (flux v u w z x - flux v v w w x)).re

theorem balance_deriv (hu : Mode V z u) (hv : Mode V w v) (hz : 0 < z.im) (hw : 0 < w.im)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (balance u v z w) (weight x * ‖u x - v x‖ ^ 2) x := by
  have d := ((green hu hu hz hz hx).sub (green hu hv hz hw hx)).sub
    ((green hv hu hw hz hx).sub (green hv hv hw hw hx))
  have he : (weight x : ℂ) * u x * conj (u x) - weight x * u x * conj (v x) -
      (weight x * v x * conj (u x) - weight x * v x * conj (v x)) =
      ↑(weight x * ‖u x - v x‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, ← Complex.mul_conj, map_sub]
    ring
  rw [he] at d
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d

theorem vanish {f g : ℝ → ℝ} (d : ∀ x > 0, HasDerivAt f (g x) x)
    (p : ∀ x > 0, 0 ≤ g x) (left : Tendsto f (𝓝[>] 0) (𝓝 0))
    (right : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) : g x = 0 := by
  have diff : DifferentiableOn ℝ f (Ioi 0) :=
    fun y hy => (d y hy).differentiableAt.differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Ioi 0) diff.continuousOn
    (diff.mono interior_subset) (fun y hy => by
      rw [(d y (interior_subset hy)).deriv]
      exact p y (interior_subset hy))
  have eq : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    apply le_antisymm
    · apply ge_of_tendsto right
      filter_upwards [eventually_gt_atTop y] with t ht
      exact mono hy (hy.trans ht) ht.le
    · apply le_of_tendsto left
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)]
        with t ht hty
      exact mono ht hy (le_of_lt hty)
  rw [← (d x hx).deriv, eq.deriv_eq, deriv_const]


def scale (x : ℝ) : ℂ := ↑(Real.sqrt (Real.sqrt x))

def amplitude (u : ℝ → ℂ) (x : ℝ) := scale x * u x

def slope (u : ℝ → ℂ) (x : ℝ) := scale x * (deriv u x + u x / (4 * x))

def correction (z : ℂ) := -2 * ((105 / 32) / 16 + 43 / 96 + 4 * z / 9)

structure Ends (z : ℂ) (u : ℝ → ℂ) : Prop where
  lead : Tendsto (amplitude u) (𝓝[>] 0) (𝓝 1)
  amplitude_rate : Tendsto (fun x => (amplitude u x - 1) / (Real.sqrt x : ℂ)) (𝓝[>] 0) (𝓝 0)
  even_slope : Tendsto (fun x => (slope u x - correction z) / (Real.sqrt x : ℂ)) (𝓝[>] 0) (𝓝 0)
  decay : Tendsto u atTop (𝓝 0)
  decay' : Tendsto (deriv u) atTop (𝓝 0)

theorem Ends.infinity (a : Ends z u) (b : Ends w v) :
    Tendsto (flux u v z w) atTop (𝓝 0) := by
  have e := ((a.decay.mul (Complex.continuous_conj.continuousAt.tendsto.comp b.decay')).sub
    (a.decay'.mul (Complex.continuous_conj.continuousAt.tendsto.comp b.decay))).div_const
      (conj w - z)
  simp only [zero_mul, sub_zero, zero_div] at e
  exact e

theorem Ends.throat_separated (a : Ends z u) (b : Ends w v)
    (hn : conj w - z ≠ 0) :
    Tendsto (fun x => flux u v z w x + 8 / (9 * (Real.sqrt x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have l := (((a.lead.mul (Complex.continuous_conj.continuousAt.tendsto.comp b.even_slope)).add
    (a.amplitude_rate.mul_const (conj (correction w)))).sub
    ((a.even_slope.mul (Complex.continuous_conj.continuousAt.tendsto.comp b.lead)).add
      ((Complex.continuous_conj.continuousAt.tendsto.comp b.amplitude_rate).mul_const
        (correction z)))).div_const (conj w - z)
  simp only [map_zero, mul_zero, zero_mul, add_zero, sub_zero, zero_div] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  have hs : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have ht : scale x * scale x = (Real.sqrt x : ℂ) := by
    rw [scale, ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hc : conj (scale x) = scale x := Complex.conj_ofReal _
  simp only [Function.comp_apply, flux, amplitude, slope, map_div₀, map_sub, map_add, map_mul, hc,
    Complex.conj_ofReal, map_one, map_ofNat]
  have hcorr : conj (correction w) - correction z = -8 / 9 * (conj w - z) := by
    simp only [correction, map_mul, map_neg, map_add, map_div₀, map_ofNat]
    ring
  field_simp
  rw [← ht, sub_eq_iff_eq_add.mp hcorr]
  ring

theorem Ends.throat (a : Ends z u) (b : Ends w v) (hz : 0 < z.im) (hw : 0 < w.im) :
    Tendsto (fun x => flux u v z w x + 8 / (9 * (Real.sqrt x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have hn : conj w - z ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  exact Ends.throat_separated a b hn

/-- Static potential from gororoba-quantum `impedance.py`, function `equation`, at 105/32. -/
def potential (x : ℝ) : ℝ :=
  let c : ℝ := 105 / 32
  (2880 + (576*c + 14208)*x + (144*c^2 - 912*c + 55936)*x^2 +
    (216*c^2 - 1872*c + 75456)*x^3 + (81*c^2 - 648*c + 31104)*x^4) /
    (576*x^2*(x+1)^2*(3*x+4)^2)

/-- Each upper zero supplies a single normalized even solution on the physical ray. -/
structure Outgoing (M : ℂ → ℂ) where
  Y : ℂ → ℝ → ℂ
  mode : ∀ z : ℂ, 0 < z.im → M z = 0 → Mode potential z (Y z)
  ends : ∀ z : ℂ, 0 < z.im → M z = 0 → Ends z (Y z)

theorem mode_unique (hu : Mode potential z u) (hv : Mode potential w v)
    (a : Ends z u) (b : Ends w v) (hz : 0 < z.im) (hw : 0 < w.im) : z = w := by
  have l := ((a.throat a hz hz).sub (a.throat b hz hw)).sub
    ((b.throat a hw hz).sub (b.throat b hw hw))
  have r := ((a.infinity a).sub (a.infinity b)).sub ((b.infinity a).sub (b.infinity b))
  simp only [add_sub_add_right_eq_sub, sub_zero] at l r
  have eq (x : ℝ) (hx : 0 < x) : u x = v x := by
    have e := vanish (fun _ ht => balance_deriv hu hv hz hw ht)
      (fun _ ht => mul_nonneg (positive ht).le (sq_nonneg _))
      (Complex.continuous_re.continuousAt.tendsto.comp l)
      (Complex.continuous_re.continuousAt.tendsto.comp r) hx
    apply sub_eq_zero.mp
    simpa using (mul_eq_zero.mp e).resolve_left (positive hx).ne'
  have nz : ∀ᶠ x in 𝓝[>] (0 : ℝ), amplitude u x ≠ 0 :=
    a.lead.eventually (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨x, hx, hnx⟩ := (eventually_mem_nhdsWithin.and nz).exists
  have hn : u x ≠ 0 := right_ne_zero_of_mul hnx
  have e : u =ᶠ[𝓝 x] v := by
    filter_upwards [lt_mem_nhds hx] with y hy using eq y hy
  have d := e.deriv.deriv_eq
  rw [(hu.second x hx).deriv, (hv.second x hx).deriv, ← eq x hx] at d
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (positive hx).ne')
    (add_left_cancel (mul_right_cancel₀ hn d))

theorem Outgoing.unique (o : Outgoing M) (hz : 0 < z.im) (hw : 0 < w.im)
    (ez : M z = 0) (ew : M w = 0) : z = w :=
  mode_unique (o.mode z hz ez) (o.mode w hw ew) (o.ends z hz ez) (o.ends w hw ew) hz hw

def physical (z : ℂ) : Prop := ∃ u, Mode potential z u ∧ Ends z u

theorem physical_conj (hz : physical z) : physical (conj z) := by
  obtain ⟨u, hu, a⟩ := hz
  let v := fun x => conj (u x)
  have dv (x : ℝ) (hx : 0 < x) : HasDerivAt v (conj (deriv u x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hu.first x hx).hasDerivAt
  have eq : ∀ᶠ x in 𝓝[>] (0 : ℝ), deriv v x = conj (deriv u x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx using (dv x hx).deriv
  have cp (x : ℝ) : conj (amplitude u x) = amplitude v x := by
    simp [amplitude, scale, v]
  refine ⟨v, ⟨fun x hx => (dv x hx).differentiableAt, ?_⟩, ?_⟩
  · intro x hx
    have e := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hu.second x hx)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_add,
      Complex.conj_ofReal] at e
    apply e.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy using (dv y hy).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := Complex.continuous_conj.continuousAt.tendsto.comp a.lead
    rw [map_one] at e
    exact e.congr' (Eventually.of_forall cp)
  · have e := Complex.continuous_conj.continuousAt.tendsto.comp a.amplitude_rate
    rw [map_zero] at e
    exact e.congr' (Eventually.of_forall fun x => by simp [cp])
  · have e := Complex.continuous_conj.continuousAt.tendsto.comp a.even_slope
    rw [map_zero] at e
    refine e.congr' ?_
    filter_upwards [eq] with x hx
    simp [slope, scale, correction, hx, v, map_ofNat]
  · have e := Complex.continuous_conj.continuousAt.tendsto.comp a.decay
    rw [map_zero] at e
    exact e
  · have e := Complex.continuous_conj.continuousAt.tendsto.comp a.decay'
    rw [map_zero] at e
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using (dv x hx).deriv.symm

theorem physical_count (h : LocalModel M) (data : Samples M)
    (connection : ∀ z ∈ closedBall q radius, M z = 0 → physical z) :
    ∃! z, 0 < z.im ∧ physical z := by
  obtain ⟨z, hd, ez, _⟩ := h.root data
  have hz : 0 < z.im := lt_trans (by norm_num) (location hd).2.2.1
  obtain ⟨u, hu, a⟩ := connection z hd ez
  refine ⟨z, ⟨hz, u, hu, a⟩, ?_⟩
  rintro w ⟨hw, v, hv, b⟩
  exact mode_unique hv hu b a hw hz

theorem conjugate_pair (h : LocalModel M) (data : Samples M)
    (connection : ∀ z ∈ closedBall q radius, M z = 0 → physical z) :
    ∃ z ∈ closedBall q radius, 0 < z.im ∧ physical z ∧ physical (conj z) ∧
      ∀ w : ℂ, w.im ≠ 0 → physical w → w = z ∨ w = conj z := by
  obtain ⟨z, hd, ez, _⟩ := h.root data
  have hz : 0 < z.im := lt_trans (by norm_num) (location hd).2.2.1
  have p := connection z hd ez
  refine ⟨z, hd, hz, p, physical_conj p, ?_⟩
  obtain ⟨u, hu, a⟩ := p
  intro w hw pw
  rcases lt_or_gt_of_ne hw with neg | pos
  · obtain ⟨v, hv, b⟩ := physical_conj pw
    have e := mode_unique hv hu b a (by rw [Complex.conj_im]; exact neg_pos.mpr neg) hz
    right
    rw [← e, starRingEnd_self_apply]
  · obtain ⟨v, hv, b⟩ := pw
    exact Or.inl (mode_unique hv hu b a pos hz)

theorem count (h : LocalModel M) (data : Samples M) (o : Outgoing M) :
    ∃ z ∈ closedBall q radius, z ∈ box ∧ M z = 0 ∧ analyticOrderAt M z = 1 ∧
      ∀ w : ℂ, 0 < w.im → M w = 0 → w = z := by
  obtain ⟨z, hz, e, order⟩ := h.root data
  exact ⟨z, hz, location hz, e, order, fun _ hw ew =>
    Outgoing.unique o hw (lt_trans (by norm_num) (location hz).2.2.1) ew e⟩

theorem box_count (h : LocalModel M) (data : Samples M) (o : Outgoing M) :
    ∃! z, z ∈ box ∧ M z = 0 := by
  obtain ⟨z, _, hb, e, _, unique⟩ := count h data o
  exact ⟨z, ⟨hb, e⟩, fun _ hw => unique _ (lt_trans (by norm_num) hw.1.2.2.1) hw.2⟩

private theorem growing {z : ℂ} (hz : 0 < z.im) :
    ∃ s : ℂ, 0 < s.re ∧ 0 < s.im ∧ s ^ 2 = z := by
  have hn : z ≠ 0 := fun e => by simp [e] at hz
  let t := Complex.exp (Complex.log z / 2)
  have e : t ^ 2 = z := by
    unfold t
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hn]
  rw [← e, sq, Complex.mul_im] at hz
  by_cases h : 0 < t.re
  · exact ⟨t, h, by by_contra! hn'; nlinarith, e⟩
  · refine ⟨-t, ?_, ?_, by rw [neg_sq, e]⟩
    · rw [Complex.neg_re, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt h) (fun he => by simp [he] at hz)
    · rw [Complex.neg_im, neg_pos]
      by_contra! he
      nlinarith

theorem frequency (h : LocalModel M) (data : Samples M) (o : Outgoing M) :
    ∃! s : ℂ, 0 < s.re ∧ 0 < s.im ∧ M (s ^ 2) = 0 := by
  obtain ⟨z, _, hb, e, _, unique⟩ := count h data o
  obtain ⟨s, hs, hi, he⟩ := growing (lt_trans (by norm_num) hb.2.2.1)
  refine ⟨s, ⟨hs, hi, by rw [he, e]⟩, ?_⟩
  rintro t ⟨ht, hit, et⟩
  have eq : t ^ 2 = s ^ 2 := (unique _ (by rw [sq, Complex.mul_im]; positivity) et).trans he.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with r | r
  · exact r
  · rw [r, Complex.neg_re] at ht
    linarith

theorem left_of_edge (h : LocalModel M) (data : Samples M) (o : Outgoing M)
    {s : ℂ} (hs : 0 < s.re) (hi : 0 < s.im) (e : M (s ^ 2) = 0) : s.re < 0.0007 := by
  obtain ⟨z, hd, hb, _, _, unique⟩ := count h data o
  have eq := unique _ (by rw [sq, Complex.mul_im]; positivity) e
  rw [← eq, sq] at hb
  obtain ⟨_, hr, _, _⟩ := hb
  rw [Complex.mul_re] at hr
  rw [← eq, mem_closedBall, dist_eq_norm] at hd
  have him := (Complex.abs_im_le_norm _).trans hd
  rw [Complex.sub_im, sq, Complex.mul_im] at him
  replace him := le_trans (le_abs_self _) him
  simp only [q, radius] at him
  have hl : 0.01 < s.im := by
    by_contra! he
    nlinarith [sq_nonneg s.re]
  by_contra! he
  have lower := mul_le_mul he hl.le (by norm_num) hs.le
  rw [mul_comm s.im] at him
  norm_num at lower him
  linarith only [lower, him]


def fromEnergy (a b : ℂ) (analytic : DifferentiableOn ℂ M (ball q 0.0001))
    (energy : ∀ z ∈ ball q 0.0001, ‖M z - b * z - a‖ ≤ 270 * ‖z‖ ^ 2) :
    LocalModel M where
  a := a
  b := b
  analytic := analytic
  remainder z hz := by
    have hq : ‖q‖ ≤ 0.001119 := by
      apply (Complex.norm_le_abs_re_add_abs_im q).trans
      norm_num [q]
    have h : ‖z‖ ≤ 0.001219 := by
      rw [mem_ball, dist_eq_norm] at hz
      linarith [norm_sub_norm_le z q]
    apply (energy z hz).trans
    nlinarith [norm_nonneg z]

theorem calibration : Samples (fun z => 2 * (z - q)) := by
  constructor
  · norm_num
  · norm_num [step]

theorem reversed : ¬ Samples (fun z => -2 * (z - q)) := by
  intro bad
  have e := bad.difference
  rw [show -2 * (q + step - q) - -2 * (q - q) - 2 * (step : ℂ) =
    -4 * (step : ℂ) by ring, norm_mul, norm_neg, Complex.norm_real] at e
  norm_num [step] at e

end
end GororobaMath.Cataldo.PhysicalCount
