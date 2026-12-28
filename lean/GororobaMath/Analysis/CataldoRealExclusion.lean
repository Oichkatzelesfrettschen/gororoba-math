/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoPhysicalCount
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Real temporal rates at stiffness 105/32

The spectral parameter is z = s² for temporal rate s. The real diagonal
uses t ≥ 0 in u′′ = (V + t A)u. Its boundary term adds the positive
multiplier (16x/9 + x²) times Re(u′ conj u) to (−4/9 − 3x/4)|u|².
The normalized throat has unit leading amplitude and both components
decay at infinity. One physical upper mode excludes every real s.

The matching convention takes exterior logarithmic derivative −f and
impedance −3(JE + f E)/(2(JR + f R)). The pair count assumes the
differentiable data, flux signs, energy bounds, samples and matched
columns. It leaves negative real z outside the real-rate exclusion.
-/

@[expose] public section

open Set Filter Topology
open scoped ComplexConjugate

namespace GororobaMath.Cataldo.PhysicalCount

noncomputable section

def multiplier (x : ℝ) := 16/9*x + x^2
def offset (x : ℝ) := -4/9 - 3/4*x
def margin (x t : ℝ) :=
  multiplier x * (potential x + t * weight x - 1/(16*x^2)) - 3/4 - weight x

theorem margin_pos {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : 0 < margin x t := by
  have h : 0 < margin x 0 := by
    unfold margin multiplier potential weight
    dsimp only
    field_simp
    ring_nf
    positivity
  unfold margin at *
  have hb : 0 < multiplier x := by unfold multiplier; positivity
  linarith [mul_nonneg hb.le (mul_nonneg ht (positive hx).le)]

variable {u v : ℝ → ℂ} {t : ℝ} {z : ℂ}

def square (u : ℝ → ℂ) (x : ℝ) := ‖u x‖^2
def cross (u : ℝ → ℂ) (x : ℝ) := (deriv u x * conj (u x)).re
def boundary (u : ℝ → ℂ) (x : ℝ) :=
  offset x * square u x + multiplier x * cross u x

theorem square_deriv (hu : Mode potential t u) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (square u) (2 * cross u x) x := by
  have d := (hu.first x hx).hasDerivAt
  have e := d.mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x d)
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt x e using 1
  · funext y
    change ‖u y‖ ^ 2 = (u y * conj (u y)).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · change _ = (deriv u x * conj (u x) + u x * conj (deriv u x)).re
    simp only [cross, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

theorem cross_deriv (hu : Mode potential t u) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cross u) ((potential x + t * weight x) * square u x + ‖deriv u x‖^2) x := by
  have d := (hu.first x hx).hasDerivAt
  have e := (hu.second x hx).mul
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x d)
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt x e using 1
  · rfl
  · simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Function.comp_apply,
      mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.reCLM_apply, Complex.ofReal_re, square]

theorem cross_nonpos (hu : Mode potential t u) (a : Ends t u) (ht : 0 ≤ t)
    {x : ℝ} (hx : 0 < x) : cross u x ≤ 0 := by
  have diff : DifferentiableOn ℝ (cross u) (Ioi 0) :=
    fun y hy => (cross_deriv hu hy).differentiableAt.differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Ioi 0) diff.continuousOn
    (diff.mono interior_subset) (fun y hy => by
      have hp : 0 < y := interior_subset hy
      rw [(cross_deriv hu hp).deriv]
      have h := margin_pos hp ht
      have hb : 0 < multiplier y := by unfold multiplier; positivity
      have hq : 0 < potential y + t * weight y := by
        unfold margin at h
        by_contra! hn
        have he : potential y + t * weight y - 1/(16*y^2) ≤ 0 :=
          sub_nonpos.mpr (hn.trans (by positivity))
        linarith [mul_nonpos_of_nonneg_of_nonpos hb.le he, positive hp]
      unfold square
      positivity)
  have e := a.decay'.mul (Complex.continuous_conj.continuousAt.tendsto.comp a.decay)
  rw [zero_mul] at e
  have r : Tendsto (cross u) atTop (𝓝 0) := Complex.continuous_re.continuousAt.tendsto.comp e
  apply ge_of_tendsto r
  filter_upwards [eventually_gt_atTop x] with y hy using mono hx (hx.trans hy) hy.le

def excess (u : ℝ → ℂ) (t x : ℝ) :=
  multiplier x * ‖deriv u x + u x / (4*x)‖ ^ 2 + margin x t * square u x

theorem boundary_deriv (hu : Mode potential t u) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (boundary u) (weight x * square u x + excess u t x) x := by
  have da : HasDerivAt offset (-3/4) x := by
    unfold offset
    convert (((hasDerivAt_id' x).const_mul (3/4)).const_sub (-4/9)) using 1
    ring
  have db : HasDerivAt multiplier (16/9 + 2*x) x := by
    unfold multiplier
    have d := ((hasDerivAt_id' x).const_mul (16/9)).add ((hasDerivAt_id' x).pow 2)
    norm_num at d
    exact d
  have e := (da.mul (square_deriv hu hx)).add (db.mul (cross_deriv hu hx))
  convert e using 1
  · rfl
  · simp only [excess, square, margin, cross, multiplier, offset, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, show (4 : ℂ) * x = ↑(4*x : ℝ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.div_ofReal_im]
    field_simp
    ring

theorem mixed_derivative (hu : Mode potential t u) (hv : Mode potential z v) (hz : 0 < z.im)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => (flux v v z z y - flux u v t z y - flux v u z t y).re)
      (weight x * ‖u x - v x‖ ^ 2 - weight x * square u x) x := by
  have hn : conj z - (t : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [Complex.conj_im, Complex.ofReal_im] at this
    linarith
  have hm : conj (t : ℂ) - z ≠ 0 := by
    intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [Complex.conj_im, Complex.ofReal_im] at this
    linarith
  have d := ((green hv hv hz hz hx).sub (green_separated hu hv hn hx)).sub
    (green_separated hv hu hm hx)
  have he : (weight x : ℂ) * v x * conj (v x) - weight x * u x * conj (v x) -
      weight x * v x * conj (u x) =
      ↑(weight x * ‖u x - v x‖ ^ 2 - weight x * square u x) := by
    simp only [square, ← Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.ofReal_mul,
      ← Complex.mul_conj, map_sub]
    ring
  rw [he] at d
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d

theorem boundary_limit (a : Ends t u) :
    Tendsto (fun x => boundary u x + 8 / (9 * Real.sqrt x)) (𝓝[>] 0) (𝓝 0) := by
  have sr : Tendsto (fun x : ℝ => (Real.sqrt x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have e := (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
      (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [Function.comp_apply, Real.sqrt_zero, Complex.ofReal_zero] at e
    exact e
  have sqr : Tendsto (slope u) (𝓝[>] 0) (𝓝 (correction t)) := by
    have e := (a.even_slope.mul sr).add_const (correction t)
    rw [zero_mul, zero_add] at e
    refine e.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'),
      sub_add_cancel]
  have pc := Complex.continuous_conj.continuousAt.tendsto.comp a.lead
  have rc := Complex.continuous_conj.continuousAt.tendsto.comp a.amplitude_rate
  have r := (((a.amplitude_rate.mul pc).add rc).const_mul (-8/9 : ℂ)).add
    ((sr.mul (((((sr.mul sr).const_add (16/9 : ℂ)).mul sqr).sub a.lead))).mul pc)
  simp only [map_zero, zero_mul, add_zero, mul_zero] at r
  have rr := Complex.continuous_re.continuousAt.tendsto.comp r
  refine rr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  have hs : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have ht : scale x * scale x = (Real.sqrt x : ℂ) := by
    rw [scale, ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hr : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = x := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]
  have hc : conj (scale x) = scale x := Complex.conj_ofReal _
  have eq : -8/9 * ((amplitude u x - 1) / (Real.sqrt x : ℂ) * conj (amplitude u x) +
        conj ((amplitude u x - 1) / (Real.sqrt x : ℂ))) +
      Real.sqrt x * ((16/9 + (Real.sqrt x : ℂ) * Real.sqrt x) * slope u x -
        amplitude u x) * conj (amplitude u x) =
      (offset x : ℂ) * (u x * conj (u x)) + multiplier x * (deriv u x * conj (u x)) +
        8 / (9 * (Real.sqrt x : ℂ)) := by
    simp only [amplitude, slope, map_div₀, map_sub, map_mul, hc, Complex.conj_ofReal,
      map_one, offset, multiplier]
    push_cast
    have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
    rw [← hr, ← ht]
    ring
  change _ = boundary u x + _
  simp only [Function.comp_apply, eq, Complex.add_re,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, boundary, square, cross]
  norm_cast
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

def mixed (u v : ℝ → ℂ) (t : ℝ) (z : ℂ) (x : ℝ) :=
  (flux v v z z x - flux u v t z x - flux v u z t x).re

theorem exclude_real (hz : 0 < z.im) (p : physical z) (ht : 0 ≤ t) : ¬ physical t := by
  obtain ⟨v, hv, b⟩ := p
  rintro ⟨u, hu, a⟩
  have hn : conj z - (t : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [Complex.conj_im, Complex.ofReal_im] at this
    linarith
  have hm : conj (t : ℂ) - z ≠ 0 := by
    intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [Complex.conj_im, Complex.ofReal_im] at this
    linarith
  let f := fun x => mixed u v t z x + boundary u x
  let g := fun x => weight x * ‖u x - v x‖ ^ 2 + excess u t x
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have e := (mixed_derivative hu hv hz hx).add (boundary_deriv hu hx)
    rw [← add_assoc, sub_add_cancel] at e
    exact e
  have pos (x : ℝ) (hx : 0 < x) : margin x t * square u x ≤ g x := by
    have hb : 0 < multiplier x := by unfold multiplier; positivity
    exact le_trans (le_add_of_nonneg_left (mul_nonneg hb.le (sq_nonneg _)))
      (le_add_of_nonneg_left (mul_nonneg (positive hx).le (sq_nonneg _)))
  have left : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have e := ((b.throat b hz hz).sub (a.throat_separated b hn)).sub
      (b.throat_separated a hm)
    simp only [add_sub_add_right_eq_sub, sub_zero] at e
    have l := (Complex.continuous_re.continuousAt.tendsto.comp e).add (boundary_limit a)
    rw [Complex.zero_re, add_zero] at l
    refine l.congr' (Eventually.of_forall fun x => ?_)
    simp only [f, mixed, Function.comp_apply, Complex.sub_re, Complex.add_re]
    norm_cast
    ring
  have r := ((b.infinity b).sub (a.infinity b)).sub (b.infinity a)
  simp only [sub_zero] at r
  have right : Tendsto (mixed u v t z) atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp r
  have diff : DifferentiableOn ℝ f (Ioi 0) :=
    fun y hy => (d y hy).differentiableAt.differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Ioi 0) diff.continuousOn
    (diff.mono interior_subset) (fun y hy => by
      have hp : 0 < y := interior_subset hy
      rw [(d y hp).deriv]
      exact (mul_nonneg (margin_pos hp ht).le (sq_nonneg _)).trans (pos y hp))
  have eq (x : ℝ) (hx : 0 < x) : f x = 0 := by
    apply le_antisymm
    · apply ge_of_tendsto right
      filter_upwards [eventually_gt_atTop x] with y hy
      have hp := hx.trans hy
      apply (mono hx hp hy.le).trans
      apply add_le_of_nonpos_right
      have ha : offset y ≤ 0 := by unfold offset; linarith
      have hb : 0 < multiplier y := by unfold multiplier; positivity
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))
        (mul_nonpos_of_nonneg_of_nonpos hb.le (cross_nonpos hu a ht hp))
    · apply le_of_tendsto left
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
        with y hy hyx using mono hy hx (le_of_lt hyx)
  have nz : ∀ᶠ x in 𝓝[>] (0 : ℝ), amplitude u x ≠ 0 :=
    a.lead.eventually (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨x, hx, hnx⟩ := (eventually_mem_nhdsWithin.and nz).exists
  have e : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hx] with y hy using eq y hy
  have hp := pos x hx
  rw [← (d x hx).deriv, e.deriv_eq, deriv_const] at hp
  exact (mul_pos (margin_pos hx ht) (pow_pos (norm_pos_iff.mpr
    (show u x ≠ 0 from right_ne_zero_of_mul hnx)) 2)).not_ge hp

/-- One upper solution excludes every real temporal rate, including the threshold. -/
theorem no_real_rate (hz : 0 < z.im) (p : physical z) (s : ℝ) :
    ¬ physical ((s : ℂ) ^ 2) := by
  rw [← Complex.ofReal_pow]
  exact exclude_real hz p (sq_nonneg s)

theorem growing_spectrum {M : ℂ → ℂ} (h : LocalModel M) (data : Samples M)
    (connection : ∀ z ∈ Metric.closedBall q radius, M z = 0 → physical z) :
    ∃ z ∈ Metric.closedBall q radius, 0 < z.im ∧ physical z ∧ physical (conj z) ∧
      ∀ s : ℂ, 0 < s.re → physical (s ^ 2) → s ^ 2 = z ∨ s ^ 2 = conj z := by
  obtain ⟨z, hd, hz, p, pc, pair⟩ := conjugate_pair h data connection
  refine ⟨z, hd, hz, p, pc, ?_⟩
  intro s hs ps
  apply pair _ _ ps
  intro e
  rw [sq, Complex.mul_im] at e
  have hi : s.im = 0 := by
    apply (mul_eq_zero.mp (show s.re * s.im = 0 by linarith)).resolve_left hs.ne'
  have he : (s.re : ℂ) = s := Complex.ext rfl (by rw [Complex.ofReal_im, hi])
  exact no_real_rate hz p s.re (by rw [he]; exact ps)

open Metric

/-- Values and logarithmic derivatives of the two throat columns, and the
negative logarithmic derivative of the exterior solution at the same match. -/
structure Match where
  E : ℂ → ℂ
  R : ℂ → ℂ
  JE : ℂ → ℂ
  JR : ℂ → ℂ
  f : ℂ → ℂ
  dE : DifferentiableOn ℂ E (ball q 0.0001)
  dR : DifferentiableOn ℂ R (ball q 0.0001)
  dJE : DifferentiableOn ℂ JE (ball q 0.0001)
  dJR : DifferentiableOn ℂ JR (ball q 0.0001)
  df : DifferentiableOn ℂ f (ball q 0.0001)
  interior : ∀ z ∈ ball q 0.0001, 0 < (JR z * conj (R z)).re
  exterior : ∀ z ∈ ball q 0.0001, 0 ≤ (f z).re

namespace Match

variable (m : Match)

def numerator (z : ℂ) := m.JE z + m.f z * m.E z
def denominator (z : ℂ) := m.JR z + m.f z * m.R z
def impedance (z : ℂ) := -3 * m.numerator z / (2 * m.denominator z)

theorem separated {z : ℂ} (hz : z ∈ ball q 0.0001) : m.denominator z ≠ 0 := by
  intro e
  have he := congrArg (fun y => (y * conj (m.R z)).re) e
  simp only [denominator, add_mul, mul_assoc, Complex.mul_conj, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    zero_mul, Complex.zero_re] at he
  have hp := m.interior z hz
  rw [Complex.mul_re] at hp
  linarith [mul_nonneg (m.exterior z hz) (Complex.normSq_nonneg (m.R z))]

theorem analytic : DifferentiableOn ℂ m.impedance (ball q 0.0001) := by
  exact ((differentiableOn_const (-3 : ℂ)).mul (m.dJE.add (m.df.mul m.dE))).div
    ((differentiableOn_const (2 : ℂ)).mul (m.dJR.add (m.df.mul m.dR)))
    (fun _ hz => mul_ne_zero (by norm_num) (m.separated hz))

/-- Energy data after subtracting the static profile. The three scalar
bounds describe coercivity, the static norm and the finite-part pairing. -/
structure Energy (a b z : ℂ) where
  profile : ℝ
  difference : ℝ
  pairing : ℂ
  nonneg : 0 ≤ difference
  static : profile ^ 2 ≤ 27
  coercive : difference ^ 2 / 10 ≤ ‖z‖ * profile * difference
  cauchy : ‖pairing‖ ≤ profile * difference
  identity : m.impedance z - b * z - a = -z * pairing

theorem quadratic {a b z : ℂ} (e : m.Energy a b z) :
    ‖m.impedance z - b * z - a‖ ≤ 270 * ‖z‖ ^ 2 := by
  rw [e.identity, norm_mul, norm_neg]
  have h : ‖e.pairing‖ ≤ 270 * ‖z‖ := by
    rcases e.nonneg.eq_or_lt with hd | hd
    · have hc := e.cauchy
      rw [← hd, mul_zero] at hc
      exact hc.trans (by positivity)
    have hp := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans e.cauchy) hd
    have he : e.difference ≤ 10 * ‖z‖ * e.profile := by
      apply le_of_mul_le_mul_right _ hd
      linarith [e.coercive]
    calc
      _ ≤ e.profile * e.difference := e.cauchy
      _ ≤ e.profile * (10 * ‖z‖ * e.profile) := mul_le_mul_of_nonneg_left he hp
      _ ≤ 270 * ‖z‖ := by linarith [mul_le_mul_of_nonneg_left e.static (norm_nonneg z)]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg z)).trans (by apply le_of_eq; ring)

/-- On the physical ray the normalized exterior solution has a regular
coefficient B. Matching imposes one scalar relation on that coefficient. -/
structure Columns (z : ℂ) where
  even : ℝ → ℂ
  regular : ℝ → ℂ
  B : ℂ
  mode : Mode potential z even
  lead : Tendsto (amplitude even) (𝓝[>] 0) (𝓝 1)
  rate : Tendsto (fun x => (amplitude even x - 1) / (Real.sqrt x : ℂ)) (𝓝[>] 0) (𝓝 0)
  slope_rate : Tendsto (fun x => (slope even x - correction z) / (Real.sqrt x : ℂ))
    (𝓝[>] 0) (𝓝 0)
  match_eq : m.numerator z + B * m.denominator z = 0
  tail : Tendsto (fun x => even x + B * regular x) atTop (𝓝 0)
  tail' : Tendsto (fun x => deriv even x + B * deriv regular x) atTop (𝓝 0)

theorem connection {z : ℂ} (hz : z ∈ closedBall q radius) (c : m.Columns z)
    (h : m.impedance z = 0) : physical z := by
  have hd := m.separated (closedBall_subset_ball (by norm_num [radius]) hz)
  have hn := (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right
    (mul_ne_zero (by norm_num) hd))).resolve_left (by norm_num)
  have he := c.match_eq
  rw [hn, zero_add] at he
  have hb := (mul_eq_zero.mp he).resolve_right hd
  exact ⟨c.even, c.mode, c.lead, c.rate, c.slope_rate, by simpa [hb] using c.tail,
    by simpa [hb] using c.tail'⟩

theorem spectrum {a b : ℂ} (data : Samples m.impedance)
    (energy : ∀ z ∈ ball q 0.0001, m.Energy a b z)
    (columns : ∀ z ∈ closedBall q radius, m.Columns z) :
    ∃ z ∈ closedBall q radius, z ∈ box ∧ m.impedance z = 0 ∧
      analyticOrderAt m.impedance z = 1 ∧ 0 < z.im ∧ physical z ∧ physical (conj z) ∧
      (∀ s : ℝ, ¬ physical ((s : ℂ) ^ 2)) ∧
      ∀ w : ℂ, w.im ≠ 0 → physical w → w = z ∨ w = conj z := by
  have model := fromEnergy a b m.analytic (fun z hz => m.quadratic (energy z hz))
  obtain ⟨z, hd, hz, p, pc, pair⟩ := conjugate_pair model data
    (fun z h => m.connection h (columns z h))
  obtain ⟨w, hw, ew, order⟩ := model.root data
  have pos : 0 < w.im := lt_trans (by norm_num) (location hw).2.2.1
  have eq : w = z := (pair w pos.ne' (m.connection hw (columns w hw) ew)).resolve_right (by
    intro he
    rw [he, Complex.conj_im] at pos
    linarith)
  subst w
  exact ⟨z, hd, location hd, ew, order, hz, p, pc, no_real_rate hz p, pair⟩

end Match
end
end GororobaMath.Cataldo.PhysicalCount
