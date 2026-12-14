/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoWinding
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Two-sided radial shooting along a spectral contour

The mixed determinant pairs the outward solution at one spectral value with
the inward solution at another. Its radial derivative loses both the common
potential and the first-derivative coefficient. The conclusion concerns boundary
winding. Counting interior eigenvalues requires separate analytic hypotheses.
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
Only the starting data carry a spectral continuity hypothesis on the columns. -/
structure Family (p : Medium) where
  c : I → ℂ
  hc : Continuous c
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

theorem closed_W (closed : f.c 1 = f.c 0) : f.W 1 = f.W 0 := by rw [W, closed, W]

/-- The disk test uses initial data and radial envelopes at every contour point
between the two samples. -/
def Enclosed (s t : I) : Prop := s ≤ t ∧ ∀ r ∈ Icc s t, f.radius s r < ‖f.W s‖

/-- Convert three local rates and one scalar margin into an enclosure of
every point of the interval. The rates bound the contour and the two starts. -/
theorem enclosed_of_rates {s t : I} (hst : s ≤ t) (A C D : ℝ)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (left : ∀ r ∈ Icc s t, gap (f.o (f.c r)) (f.o (f.c s)) p.a ≤ A * (r.val - s.val))
    (curve : ∀ r ∈ Icc s t, ‖f.c s - f.c r‖ ≤ C * (r.val - s.val))
    (right : ∀ r ∈ Icc s t, gap (f.i (f.c r)) (f.i (f.c s)) p.b ≤ D * (r.val - s.val))
    (margin : (A * size (f.i (f.c s)) p.a + C * f.M * (p.b - p.a) + D * f.B) *
      (t.val - s.val) < ‖f.W s‖) (hm : 0 ≤ f.M) : f.Enclosed s t := by
  have hn {z : ℂ} (u : Column p z) (x : ℝ) : 0 ≤ size u x :=
    (norm_nonneg _).trans (le_max_left _ _)
  refine ⟨hst, fun r hr => lt_of_le_of_lt ?_ margin⟩
  have step : r.val - s.val ≤ t.val - s.val := sub_le_sub (show r.val ≤ t.val from hr.2) le_rfl
  have l := (left r hr).trans (mul_le_mul_of_nonneg_left step ha)
  have c := (curve r hr).trans (mul_le_mul_of_nonneg_left step hc)
  have d := (right r hr).trans (mul_le_mul_of_nonneg_left step hd)
  unfold radius
  calc
    _ ≤ A * (t.val - s.val) * size (f.i (f.c s)) p.a +
        C * (t.val - s.val) * f.M * (p.b - p.a) + D * (t.val - s.val) * f.B :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right l (hn _ _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c hm)
          (sub_nonneg.mpr p.ordered)))
        (mul_le_mul_of_nonneg_right d ((hn _ _).trans (f.outer r)))
    _ = _ := by ring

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

def direction (closed : f.c 1 = f.c 0) (nz : ∀ t, f.W t ≠ 0) :
    Path ((f.W 0).arg : AddCircle (2 * π)) ((f.W 0).arg : AddCircle (2 * π)) where
  toFun t := ((f.W t).arg : Angle)
  source' := rfl
  target' := by rw [f.closed_W closed]; rfl
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg_coe_angle (nz t)).comp f.continuous_W.continuousAt

theorem winding (closed : f.c 1 = f.c 0) (ts : List I) (last : ts.getLastD 0 = 1)
    (axes : ∀ s ∈ 0 :: ts, OffAxes (f.W s)) (start : sector (f.W 0) = .B)
    (trace : compress .B ((ts.map f.W).map sector) = itinerary)
    (arcs : (0 :: ts).IsChain f.Enclosed) :
    ∃ nz : ∀ t, f.W t ≠ 0, AddCircle.windingNumber (.of (.mk (f.direction closed nz))) = 1 := by
  have nz : ∀ t, f.W t ≠ 0 := by
    intro t
    apply f.covers arcs (fun h => (axes 0 (by simp)).1 (by rw [h]; rfl))
    rw [last]
    exact ⟨bot_le, le_top⟩
  refine ⟨nz, winding_one _ f.W ts last (f.closed_W closed) (fun s h => ⟨axes s h, rfl⟩)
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

def state (u : Column p z) (x : ℝ) := (u.u x, u.v x)

private def velocity (u : Column p z) (x : ℝ) :=
  (u.v x, (z * p.α x - p.β x) * u.u x - p.γ x * u.v x)

private theorem growth {a b K R : ℝ} {u v : ℝ → ℂ × ℂ}
    (du : ∀ x ∈ Icc a b, HasDerivWithinAt u (v x) (Icc a b) x)
    (h : ∀ x ∈ Icc a b, ‖v x‖ ≤ K * ‖u x‖) (hk : 0 ≤ K)
    (start : ‖u a‖ ≤ R) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖u x‖ ≤ R * Real.exp (K * (b - a)) := by
  have hr := (norm_nonneg _).trans start
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := v)
    (K := K) (ε := 0) (fun y hy => (du y hy).continuousWithinAt)
    (fun y hy => (du y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy)) start
    (fun y hy => by simpa using h y (Ico_subset_Icc_self hy)) x hx
  rw [gronwallBound_ε0] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 le_rfl) hk)) hr)

private theorem propagate (u : Column p z) {K R : ℝ}
    (hk : ∀ x ∈ Icc p.a p.b, max 1 (‖z * p.α x - p.β x‖ + ‖p.γ x‖) ≤ K)
    (start : ‖state u p.a‖ ≤ R ∨ ‖state u p.b‖ ≤ R) {x : ℝ} (hx : x ∈ Icc p.a p.b) :
    ‖state u x‖ ≤ R * Real.exp (K * (p.b - p.a)) := by
  have h1 := (le_max_left _ _).trans (hk x hx)
  have hn := zero_le_one.trans h1
  have du : ∀ r ∈ Icc p.a p.b,
      HasDerivWithinAt (state u) (velocity u r) (Icc p.a p.b) r :=
    fun r hr => (u.du r hr).prodMk (u.dv r hr)
  have bound : ∀ r ∈ Icc p.a p.b, ‖velocity u r‖ ≤ K * ‖state u r‖ := by
    intro r hr
    rw [Prod.norm_def]
    refine max_le ((norm_snd_le (state u r)).trans (le_mul_of_one_le_left
      (norm_nonneg _) h1)) ?_
    change ‖(z * p.α r - p.β r) * u.u r - p.γ r * u.v r‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul (p.γ r)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hk r hr))
      (norm_nonneg _))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (state u r)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_snd_le (state u r)) (norm_nonneg _))
  rcases start with h | h
  · exact growth du bound hn h hx
  let rev := fun r => p.a + p.b - r
  have maps : MapsTo rev (Icc p.a p.b) (Icc p.a p.b) := by
    intro r hr
    exact ⟨by unfold rev; linarith [hr.2], by unfold rev; linarith [hr.1]⟩
  have dv : ∀ r ∈ Icc p.a p.b, HasDerivWithinAt (state u ∘ rev)
      (-velocity u (rev r)) (Icc p.a p.b) r := by
    intro r hr
    simpa using (du (rev r) (maps hr)).scomp r
      ((hasDerivAt_id' r).const_sub (p.a + p.b)).hasDerivWithinAt maps
  have he := growth dv (fun r hr => by simpa using bound (rev r) (maps hr)) hn
    (R := R) (by simpa [rev] using h) (maps hx)
  simpa [rev] using he

/-- On a compact radial interval, regular coefficients and continuous initial
data suffice. Neither transported endpoint bounds nor interior parameter
continuity are inputs to this theorem. -/
theorem continuous_matching (p : Medium) (c : I → ℂ) (hc : Continuous c)
    (o i : ∀ z : ℂ, Column p z)
    (ho : Continuous fun t => state (o (c t)) p.a)
    (hi : Continuous fun t => state (i (c t)) p.b)
    (ha : ContinuousOn p.α (Icc p.a p.b)) (hb : ContinuousOn p.β (Icc p.a p.b))
    (hg : ContinuousOn p.γ (Icc p.a p.b)) {m : ℝ} (hm : m ∈ Icc p.a p.b) :
    Continuous fun t => mixed (o (c t)) (i (c t)) m := by
  have hρ : ContinuousOn p.ρ (Icc p.a p.b) :=
    fun x hx => (p.weight x hx).continuousWithinAt
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hρ.mul ha)
  obtain ⟨P, hP⟩ := isCompact_univ.exists_bound_of_continuousOn ho.continuousOn
  obtain ⟨Q, hQ⟩ := isCompact_univ.exists_bound_of_continuousOn hi.continuousOn
  have ka := continuousOn_iff_continuous_domRestrict.mp ha
  have kb := continuousOn_iff_continuous_domRestrict.mp hb
  have kg := continuousOn_iff_continuous_domRestrict.mp hg
  let k := fun r : I × Icc p.a p.b =>
    max (1 : ℝ) (‖c r.1 * p.α r.2 - p.β r.2‖ + ‖p.γ r.2‖)
  have ck : Continuous k :=
    continuous_const.max ((((hc.comp continuous_fst).mul (ka.comp continuous_snd)).sub
      (kb.comp continuous_snd)).norm.add (kg.comp continuous_snd).norm)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn ck.continuousOn
  have hk (t : I) (x : ℝ) (hx : x ∈ Icc p.a p.b) :
      max 1 (‖c t * p.α x - p.β x‖ + ‖p.γ x‖) ≤ K :=
    (le_abs_self _).trans (hK (t, ⟨x, hx⟩) (mem_univ _))
  let E := Real.exp (K * (p.b - p.a))
  have out (t : I) (x : ℝ) (hx : x ∈ Icc p.a p.b) :
      ‖state (o (c t)) x‖ ≤ P * E :=
    propagate _ (hk t) (.inl (hP t (mem_univ _))) hx
  have inn (t : I) (x : ℝ) (hx : x ∈ Icc p.a p.b) :
      ‖state (i (c t)) x‖ ≤ Q * E :=
    propagate _ (hk t) (.inr (hQ t (mem_univ _))) hx
  have outer (t : I) : size (o (c t)) p.b ≤ ‖p.ρ p.b‖ * (P * E) := by
    have ht := out t p.b (right_mem_Icc.mpr p.ordered)
    unfold size
    rw [norm_mul, norm_mul]
    exact max_le (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans ht) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans ht) (norm_nonneg _))
  have product (t s : I) (x : ℝ) (hx : x ∈ Ico p.a p.b) :
      ‖overlap (o (c t)) (i (c s)) x‖ ≤ L * (P * E) * (Q * E) := by
    have h := Ico_subset_Icc_self hx
    have l : ‖p.ρ x * p.α x‖ ≤ L := hL x h
    have u : ‖(o (c t)).u x‖ ≤ P * E := (norm_fst_le _).trans (out t x h)
    have v : ‖(i (c s)).u x‖ ≤ Q * E := (norm_fst_le _).trans (inn s x h)
    rw [overlap, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul l u (norm_nonneg _) ((norm_nonneg _).trans l)) v
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans l) ((norm_nonneg _).trans u))
  let f : Family p := ⟨c, hc, o, i, ho.fst, ho.snd, hi.fst, hi.snd,
    _, _, outer, product⟩
  exact f.continuous_W.congr fun t => (invariant _ _ hm).symm

/-- At a normalized match the unweighted determinant is continuous. -/
theorem continuous_determinant (p : Medium) (c : I → ℂ) (hc : Continuous c)
    (o i : ∀ z : ℂ, Column p z)
    (ho : Continuous fun t => state (o (c t)) p.a)
    (hi : Continuous fun t => state (i (c t)) p.b)
    (ha : ContinuousOn p.α (Icc p.a p.b)) (hb : ContinuousOn p.β (Icc p.a p.b))
    (hg : ContinuousOn p.γ (Icc p.a p.b)) {m : ℝ} (hm : m ∈ Icc p.a p.b)
    (unit : p.ρ m = 1) :
    Continuous fun t => (o (c t)).u m * (i (c t)).v m - (o (c t)).v m * (i (c t)).u m := by
  simpa only [mixed, unit, one_mul] using continuous_matching p c hc o i ho hi ha hb hg hm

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

theorem disc_slit_of_re {α β γ : ℝ} {z : ℂ} (ha : 0 < α)
    (hz : (4 * β - γ ^ 2) / (4 * α) < z.re) : disc α β γ z ∈ Complex.slitPlane := by
  have h := (div_lt_iff₀ (by positivity : 0 < 4 * α)).mp hz
  left
  simp only [disc, pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.sub_re,
    Complex.im_ofNat, Complex.sub_im, Complex.mul_im, zero_add, zero_mul]
  nlinarith

theorem disc_slit {α : ℝ} (β γ : ℝ) (ha : 0 < α) {z : ℂ} (hz : 0 < z.im) :
    disc α β γ z ∈ Complex.slitPlane := by
  have hi : (disc α β γ z).im ≠ 0 := by
    simp [disc, pow_two, ha.ne', hz.ne']
  exact Or.inr hi

theorem continuous_robin_slit {α β γ : ℝ} {z : ℂ} (hd : disc α β γ z ∈ Complex.slitPlane) :
    ContinuousAt (robin α β γ) z := by
  have hc : Continuous (disc α β γ) := by unfold disc; fun_prop
  have hs := (Complex.differentiableAt_sqrt hd).continuousAt.comp (hc.continuousAt (x := z))
  exact (continuousAt_const.sub hs).div_const _

theorem continuous_robin {α : ℝ} (β γ : ℝ) (ha : 0 < α) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (robin α β γ) z := by
  exact continuous_robin_slit (disc_slit β γ ha hz)

/-- Instantiate the spectral starts with the even series and the minus Robin
root. The radial bounds and the existence of both columns remain explicit. -/
def fromStarts (p : Medium) (c : I → ℂ) (hc : Continuous c)
    (o i : ∀ z : ℂ, Column p z) (c₀ w₀ y e : ℂ) (α β γ : ℝ)
    (coeff : (p.α p.b, p.β p.b, p.γ p.b) = ((α : ℂ), (β : ℂ), (γ : ℂ)))
    (slit : ∀ t, disc α β γ (c t) ∈ Complex.slitPlane)
    (outward : ∀ t, ((o (c t)).u p.a, (o (c t)).v p.a) = throat c₀ w₀ y e (c t))
    (inward : ∀ t, ((i (c t)).u p.b, (i (c t)).v p.b) =
      (1, robin (p.α p.b).re (p.β p.b).re (p.γ p.b).re (c t)))
    (B M : ℝ) (outer : ∀ t, size (o (c t)) p.b ≤ B)
    (product : ∀ t s, ∀ x ∈ Ico p.a p.b, ‖overlap (o (c t)) (i (c s)) x‖ ≤ M) :
    Family p where
  c := c
  hc := hc
  o := o
  i := i
  ou := ((continuous_throat c₀ w₀ y e).comp hc).fst.congr
    fun t => (congrArg Prod.fst (outward t)).symm
  ov := ((continuous_throat c₀ w₀ y e).comp hc).snd.congr
    fun t => (congrArg Prod.snd (outward t)).symm
  iu := (continuous_const (y := (1 : ℂ))).congr fun t => (congrArg Prod.fst (inward t)).symm
  iv := by
    have h : Continuous fun t => robin α β γ (c t) :=
      continuous_iff_continuousAt.mpr fun t =>
        (continuous_robin_slit (slit t)).comp hc.continuousAt
    apply h.congr
    intro t
    obtain ⟨ha, hb, hg⟩ := Prod.mk.inj coeff |>.imp_right Prod.mk.inj
    simpa only [ha, hb, hg, Complex.ofReal_re] using (congrArg Prod.snd (inward t)).symm
  B := B
  M := M
  outer := outer
  product := product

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

def calibration (c : I → ℂ) (hc : Continuous c) : Family free where
  c := c
  hc := hc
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

theorem calibration_exact (c : I → ℂ) (hc : Continuous c) (s t : I) :
    (calibration c hc).W t = c t ∧
      (calibration c hc).radius s t = ‖c t - c s‖ := by
  simp [Family.W, Family.radius, mixed, gap, size, calibration, affine, free]

/-- On [0,1] choose ρ = 1 + x, γ = 1/ρ and α = β = 1/ρ². -/
def weighted : Medium where
  a := 0
  b := 1
  ordered := zero_le_one
  α x := 1 / (1 + (x : ℂ)) ^ 2
  β x := 1 / (1 + (x : ℂ)) ^ 2
  γ x := 1 / (1 + (x : ℂ))
  ρ x := 1 + (x : ℂ)
  weight x hx := by
    have hn : 1 + (x : ℂ) ≠ 0 := by
      exact_mod_cast (show (1 : ℝ) + x ≠ 0 from (add_pos_of_pos_of_nonneg one_pos hx.1).ne')
    rw [one_div, inv_mul_cancel₀ hn]
    have he : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 x := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
    exact (he.const_add 1).hasDerivWithinAt

def flat : Column weighted 1 where
  u := fun _ => 1
  v := fun _ => 0
  du x _ := (hasDerivAt_const x _).hasDerivWithinAt
  dv x _ := by
    simpa [weighted] using (hasDerivAt_const x (0 : ℂ)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)

def rising : Column weighted 2 where
  u x := 1 + (x : ℂ)
  v := fun _ => 1
  du x _ := by
    have he : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 x := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
    exact (he.const_add 1).hasDerivWithinAt
  dv x hx := by
    have hn : 1 + (x : ℂ) ≠ 0 := by
      exact_mod_cast (show (1 : ℝ) + x ≠ 0 from (add_pos_of_pos_of_nonneg one_pos hx.1).ne')
    change HasDerivWithinAt _ ((2 * (1 / (1 + (x : ℂ)) ^ 2) - 1 / (1 + (x : ℂ)) ^ 2) *
      (1 + (x : ℂ)) - 1 / (1 + (x : ℂ)) * 1) _ _
    convert (hasDerivAt_const x (1 : ℂ)).hasDerivWithinAt using 1
    field_simp
    ring

theorem weighted_test (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    mixed flat rising x = 1 + (x : ℂ) ∧
    HasDerivWithinAt (mixed flat rising) 1 (Icc (0 : ℝ) 1) x := by
  refine ⟨by simp [mixed, flat, rising, weighted], ?_⟩
  have hn : 1 + (x : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + x ≠ 0 from (add_pos_of_pos_of_nonneg one_pos hx.1).ne')
  convert mixed_deriv flat rising hx using 1 <;> try rfl
  simp only [overlap, weighted, flat, rising]
  field_simp
  ring

theorem weighted_reverse (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (mixed rising flat) (-1) (Icc (0 : ℝ) 1) x := by
  have h : mixed rising flat = -mixed flat rising := by
    funext y
    simp only [mixed, Pi.neg_apply]
    ring
  rw [h]
  exact (weighted_test x hx).2.neg

end
end GororobaMath.Cataldo.Shooting
