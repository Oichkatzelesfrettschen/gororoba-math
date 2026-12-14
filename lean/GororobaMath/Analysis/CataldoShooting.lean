/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoWinding
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Two-sided radial shooting along a spectral contour

The mixed determinant pairs the outward solution at one spectral value with
the inward solution at another. Its radial derivative loses both the common
potential and the first-derivative coefficient.
-/

@[expose] public section

open Real unitInterval Set Filter Topology

namespace GororobaMath.Cataldo.Shooting

noncomputable section

/-- The reduced radial equation on a finite interval away from the throat. -/
structure Medium where
  a : ℝ
  b : ℝ
  ordered : a ≤ b
  α : ℝ → ℂ
  β : ℝ → ℂ
  γ : ℝ → ℂ
  ρ : ℝ → ℂ
  weight : ∀ x ∈ Icc a b, HasDerivWithinAt ρ (γ x * ρ x) (Icc a b) x

structure Column (p : Medium) (z : ℂ) where
  u : ℝ → ℂ
  v : ℝ → ℂ
  du : ∀ x ∈ Icc p.a p.b, HasDerivWithinAt u (v x) (Icc p.a p.b) x
  dv : ∀ x ∈ Icc p.a p.b, HasDerivWithinAt v
    ((z * p.α x - p.β x) * u x - p.γ x * v x) (Icc p.a p.b) x

variable {p : Medium} {z w : ℂ}

def mixed (o : Column p z) (i : Column p w) (x : ℝ) :=
  p.ρ x * (o.u x * i.v x - o.v x * i.u x)

def overlap (o : Column p z) (i : Column p w) (x : ℝ) :=
  p.ρ x * p.α x * o.u x * i.u x

theorem mixed_deriv (o : Column p z) (i : Column p w) {x : ℝ} (hx : x ∈ Icc p.a p.b) :
    HasDerivWithinAt (mixed o i) ((w - z) * overlap o i x) (Icc p.a p.b) x := by
  convert (p.weight x hx).mul
    (((o.du x hx).mul (i.dv x hx)).sub ((o.dv x hx).mul (i.du x hx))) using 1
  · rfl
  · simp only [overlap, Pi.sub_apply, Pi.mul_apply]
    ring

theorem variation (o : Column p z) (i : Column p w) {M : ℝ}
    (bound : ∀ x ∈ Ico p.a p.b, ‖overlap o i x‖ ≤ M) {x : ℝ} (hx : x ∈ Icc p.a p.b) :
    ‖mixed o i x - mixed o i p.a‖ ≤ ‖w - z‖ * M * (x - p.a) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (fun y hy => mixed_deriv o i hy) (fun y hy => ?_) x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (bound y hy) (norm_nonneg _)

theorem invariant (o i : Column p z) {x : ℝ} (hx : x ∈ Icc p.a p.b) :
    mixed o i x = mixed o i p.a := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    (fun y hy => mixed_deriv o i hy) (by intros; simp) x hx
  simpa [sub_eq_zero] using h

/-- Initial data at one end and the transported column from the other end. -/
def gap (o : Column p z) (q : Column p w) (x : ℝ) :=
  ‖o.u x - q.u x‖ + ‖o.v x - q.v x‖

def size (o : Column p z) (x : ℝ) := max ‖p.ρ x * o.u x‖ ‖p.ρ x * o.v x‖

private theorem endpoint (o : Column p z) (q : Column p w) {r : ℂ}
    (i : Column p r) (x : ℝ) :
    ‖mixed o i x - mixed q i x‖ ≤ gap o q x * size i x := by
  rw [show mixed o i x - mixed q i x =
      (o.u x - q.u x) * (p.ρ x * i.v x) - (o.v x - q.v x) * (p.ρ x * i.u x) by
        unfold mixed
        ring, gap, add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul (o.v x - q.v x)]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))

/-- Each column solves the radial equation on the entire truncated interval.
Only the starting data carry a continuity hypothesis. -/
structure Family (p : Medium) where
  c : I → ℂ
  hc : Continuous c
  closed : c 1 = c 0
  o : ∀ z : ℂ, Column p z
  i : ∀ z : ℂ, Column p z
  ou : Continuous fun t => (o (c t)).u p.a
  ov : Continuous fun t => (o (c t)).v p.a
  iu : Continuous fun t => (i (c t)).u p.b
  iv : Continuous fun t => (i (c t)).v p.b
  B : ℝ
  M : ℝ
  outer : ∀ t, size (o (c t)) p.b ≤ B
  product : ∀ t s, ∀ x ∈ Ico p.a p.b, ‖overlap (o (c t)) (i (c s)) x‖ ≤ M

namespace Family

variable (f : Family p)

def W (t : I) := mixed (f.o (f.c t)) (f.i (f.c t)) p.a

theorem at_match (t : I) {x : ℝ} (hx : x ∈ Icc p.a p.b) (hρ : p.ρ x = 1) :
    f.W t = (f.o (f.c t)).u x * (f.i (f.c t)).v x -
      (f.o (f.c t)).v x * (f.i (f.c t)).u x := by
  rw [W, ← invariant _ _ hx, mixed, hρ, one_mul]

def radius (s t : I) : ℝ :=
  gap (f.o (f.c t)) (f.o (f.c s)) p.a * size (f.i (f.c s)) p.a +
  ‖f.c s - f.c t‖ * f.M * (p.b - p.a) +
  gap (f.i (f.c t)) (f.i (f.c s)) p.b * f.B

theorem variation_bound (s t : I) : ‖f.W t - f.W s‖ ≤ f.radius s t := by
  let o := f.o (f.c t)
  let i := f.i (f.c s)
  have hb := right_mem_Icc.mpr p.ordered
  have e : f.W t - f.W s =
      (mixed o i p.a - f.W s) + (mixed o i p.b - mixed o i p.a) +
      (f.W t - mixed o i p.b) := by ring
  rw [e, radius]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (endpoint o _ i _) (variation o i (f.product t s) hb))) ?_)
  rw [W, ← invariant _ _ hb, show mixed (f.o (f.c t)) (f.i (f.c t)) p.b -
      mixed o i p.b = mixed i o p.b - mixed (f.i (f.c t)) o p.b by
        unfold mixed o
        ring, norm_sub_rev]
  exact (endpoint _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (f.outer t) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem continuous_W : Continuous f.W := by
  rw [continuous_iff_continuousAt]
  intro s
  have h : Continuous (f.radius s) := by
    unfold radius gap
    have := f.ou
    have := f.ov
    have := f.iu
    have := f.iv
    have := f.hc
    fun_prop
  have zero : f.radius s s = 0 := by simp [radius, gap]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (f.variation_bound s)
      (zero ▸ h.continuousAt (x := s)))

theorem closed_W : f.W 1 = f.W 0 := by rw [W, f.closed, W]

/-- The disk test uses initial data and radial envelopes at every contour point
between the two samples. -/
def Enclosed (s t : I) : Prop := s ≤ t ∧ ∀ r ∈ Icc s t, f.radius s r < ‖f.W s‖

private theorem inside {s t : I} (h : f.Enclosed s t) {r : I} (hr : r ∈ Icc s t) :
    0 < (f.W r / f.W s).re := by
  have hd := (f.variation_bound s r).trans_lt (h.2 r hr)
  have hp := (norm_nonneg _).trans_lt hd
  have hs := norm_pos_iff.mp hp
  have hq : ‖f.W r / f.W s - 1‖ < 1 := by
    rw [div_sub_one hs, norm_div, div_lt_one hp]
    exact hd
  have hl := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hq)).1
  rw [Complex.sub_re, Complex.one_re] at hl
  linarith

private theorem covers {s : I} {ts : List I}
    (h : (s :: ts).IsChain f.Enclosed) (hs : f.W s ≠ 0)
    {r : I} (hr : r ∈ Icc s (ts.getLastD s)) : f.W r ≠ 0 := by
  induction ts generalizing s with
  | nil =>
    have he := le_antisymm (show r ≤ s from hr.2) hr.1
    exact he.symm ▸ hs
  | cons t ts ih =>
    obtain ⟨a, b⟩ := List.isChain_cons_cons.mp h
    have hn : ∀ u ∈ Icc s t, f.W u ≠ 0 := by
      intro u hu he
      have := f.inside a hu
      simp [he] at this
    rcases le_total r t with rt | tr
    · exact hn r ⟨hr.1, rt⟩
    · rw [List.getLastD_cons] at hr
      exact ih b (hn t (right_mem_Icc.mpr a.1)) ⟨tr, hr.2⟩

open Winding

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

def direction (nz : ∀ t, f.W t ≠ 0) :
    Path ((f.W 0).arg : AddCircle (2 * π)) ((f.W 0).arg : AddCircle (2 * π)) where
  toFun t := ((f.W t).arg : Angle)
  source' := rfl
  target' := by rw [f.closed_W]; rfl
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg_coe_angle (nz t)).comp f.continuous_W.continuousAt

theorem winding (ts : List I) (last : ts.getLastD 0 = 1)
    (axes : ∀ s ∈ 0 :: ts, OffAxes (f.W s)) (start : sector (f.W 0) = .B)
    (trace : compress .B ((ts.map f.W).map sector) = itinerary)
    (arcs : (0 :: ts).IsChain f.Enclosed) :
    ∃ nz : ∀ t, f.W t ≠ 0, AddCircle.windingNumber (.of (.mk (f.direction nz))) = 1 := by
  have nz : ∀ t, f.W t ≠ 0 := by
    intro t
    apply f.covers arcs (fun h => (axes 0 (by simp)).1 (by rw [h]; rfl))
    rw [last]
    exact ⟨bot_le, le_top⟩
  refine ⟨nz, winding_one _ f.W ts last f.closed_W (fun s h => ⟨axes s h, rfl⟩)
    start trace (arcs.imp ?_)⟩
  intro s t h
  refine ⟨h.1, ?_⟩
  intro r hr he
  change ((f.W r).arg : Angle) = ((f.W s).arg : Angle) + ↑π at he
  have heq := Complex.arg_div_coe_angle (nz r) (nz s)
  rw [he, add_sub_cancel_left] at heq
  have ha := Complex.arg_coe_angle_eq_iff_eq_toReal.mp heq
  rw [Angle.toReal_pi] at ha
  exact (Complex.arg_eq_pi_iff.mp ha).1.not_ge (f.inside h hr).le

end Family

/-- The even throat series at a positive cutoff, with the derivative converted
to proper radial distance by the factor e. -/
def throat (c₀ w₀ y e z : ℂ) : ℂ × ℂ :=
  let a₂ := (c₀ - z * w₀) / 4
  (1 + a₂ * y ^ 2, 2 * a₂ * y * e)

theorem continuous_throat (c₀ w₀ y e : ℂ) : Continuous (throat c₀ w₀ y e) := by
  unfold throat
  fun_prop

def disc (α β γ : ℝ) (z : ℂ) : ℂ := (γ : ℂ) ^ 2 + 4 * (z * α - β)

def robin (α β γ : ℝ) (z : ℂ) : ℂ :=
  (-(γ : ℂ) - Complex.sqrt (disc α β γ z)) / 2

theorem continuous_robin {α : ℝ} (β γ : ℝ) (ha : 0 < α) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (robin α β γ) z := by
  have hi : (disc α β γ z).im ≠ 0 := by
    simp [disc, pow_two, ha.ne', hz.ne']
  have hd : Continuous (disc α β γ) := by unfold disc; fun_prop
  have hs := (Complex.continuousAt_sqrt (.inr hi)).comp (hd.continuousAt (x := z))
  exact (continuousAt_const.sub hs).div_const _


/-- An exact calibration on the unit interval. The columns 1 and 1 + z(x−1)
solve the free equation and their determinant recovers z. -/
def free : Medium where
  a := 0
  b := 1
  ordered := zero_le_one
  α := fun _ => 0
  β := fun _ => 0
  γ := fun _ => 0
  ρ := fun _ => 1
  weight x _ := by
    simpa using (hasDerivAt_const x (1 : ℂ)).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)

def affine (z k : ℂ) : Column free z where
  u := fun x => 1 + k * ((x : ℂ) - 1)
  v := fun _ => k
  du x _ := by
    have hx : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 x := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
    simpa [free] using (((hx.sub_const 1).const_mul k).const_add 1).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
  dv x _ := by
    simpa [free] using (hasDerivAt_const x k).hasDerivWithinAt (s := Icc (0 : ℝ) 1)

def calibration (c : I → ℂ) (hc : Continuous c) (h : c 1 = c 0) : Family free where
  c := c
  hc := hc
  closed := h
  o := fun z => affine z 0
  i := fun z => affine z z
  ou := continuous_const
  ov := continuous_const
  iu := by simp only [affine, free]; fun_prop
  iv := hc
  B := 1
  M := 0
  outer := by simp [size, affine, free]
  product := by simp [overlap, free]

theorem calibration_exact (c : I → ℂ) (hc : Continuous c) (h : c 1 = c 0) (s t : I) :
    (calibration c hc h).W t = c t ∧
      (calibration c hc h).radius s t = ‖c t - c s‖ := by
  simp [Family.W, Family.radius, mixed, gap, size, calibration, affine, free]

end
end GororobaMath.Cataldo.Shooting
