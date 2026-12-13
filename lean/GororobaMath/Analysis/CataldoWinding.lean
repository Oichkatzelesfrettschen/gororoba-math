/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Signed branch crossings on the Cataldo contour

The finite theorem computes the principal-angle sum from an open-quadrant
itinerary. The loop theorem additionally requires each intervening arc
to avoid the antipode of its initial direction.
-/

@[expose] public section

open Real unitInterval

namespace GororobaMath.Cataldo.Winding

/-- Counterclockwise from the positive real axis. -/
inductive Sector where
  | A | B | C | D
  deriving DecidableEq

open Sector

noncomputable def sector (z : ℂ) : Sector :=
  if 0 < z.im then (if 0 < z.re then A else B) else (if 0 < z.re then D else C)

def OffAxes (z : ℂ) : Prop := z.re ≠ 0 ∧ z.im ≠ 0

private theorem bounds {z : ℂ} (h : OffAxes z) :
    match sector z with
    | A => 0 < z.arg ∧ z.arg < π / 2
    | B => π / 2 < z.arg ∧ z.arg < π
    | C => -π < z.arg ∧ z.arg < -(π / 2)
    | D => -(π / 2) < z.arg ∧ z.arg < 0 := by
  have hu := Complex.arg_lt_pi_iff.mpr (Or.inr h.2)
  have hl := Complex.neg_pi_lt_arg z
  have hr : 0 < z.re → |z.arg| < π / 2 :=
    fun h' => Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl h')
  have hn : ¬ 0 < z.re → π / 2 < |z.arg| := by
    intro h'
    exact lt_of_not_ge fun e => h.1 (le_antisymm (le_of_not_gt h')
      (Complex.abs_arg_le_pi_div_two_iff.mp e))
  unfold sector
  by_cases hi : 0 < z.im
  · rw [ite_eq_left hi]
    have ha := (Complex.arg_nonneg_iff.mpr hi.le).lt_of_ne
      (fun e => h.2 (Complex.arg_eq_zero_iff.mp e.symm).2)
    by_cases hx : 0 < z.re
    · simp only [hx, ↓reduceIte]
      exact ⟨ha, (abs_lt.mp (hr hx)).2⟩
    · simp only [hx, ↓reduceIte]
      exact ⟨by simpa only [abs_of_pos ha] using hn hx, hu⟩
  · rw [ite_eq_right hi]
    have ha := Complex.arg_neg_iff.mpr ((le_of_not_gt hi).lt_of_ne h.2)
    by_cases hx : 0 < z.re
    · simp only [hx, ↓reduceIte]
      exact ⟨(abs_lt.mp (hr hx)).1, ha⟩
    · simp only [hx, ↓reduceIte]
      have hb := hn hx
      rw [abs_of_neg ha] at hb
      exact ⟨hl, by linarith⟩

/-- Opposite quadrants do not determine the shorter turn. -/
def allowed : Sector → Sector → Bool
  | A, C | C, A | B, D | D, B => false
  | _, _ => true

def jump : Sector → Sector → ℤ
  | B, C => 1
  | C, B => -1
  | _, _ => 0

private theorem edge {z w : ℂ} (hz : OffAxes z) (hw : OffAxes w)
    (ok : allowed (sector z) (sector w)) :
    (w / z).arg = w.arg - z.arg + (jump (sector z) (sector w) : ℝ) * (2 * π) := by
  have h₁ := bounds hz
  have h₂ := bounds hw
  have nz : z ≠ 0 := fun e => hz.1 (by rw [e]; rfl)
  have nw : w ≠ 0 := fun e => hw.1 (by rw [e]; rfl)
  have he := Complex.arg_coe_angle_eq_iff_eq_toReal.mp (Complex.arg_div_coe_angle nw nz)
  rw [he, ← Angle.coe_sub]
  generalize sector z = q at *
  generalize sector w = r at *
  cases q <;> cases r <;> simp only [allowed, Bool.false_eq_true] at ok
  all_goals
    dsimp only [jump] at *
    rcases h₁ with ⟨l, u⟩
    rcases h₂ with ⟨l', u'⟩
    norm_num
    first
    | apply Angle.toReal_coe_eq_self_iff.mpr; constructor <;> linarith [Real.pi_pos]
    | apply Angle.toReal_coe_eq_self_add_two_pi_iff.mpr; constructor <;> linarith [Real.pi_pos]
    | rw [← sub_eq_add_neg]; apply Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr
      constructor <;> linarith [Real.pi_pos]

def compress (q : Sector) : List Sector → List Sector
  | [] => []
  | r :: rs => if q = r then compress r rs else r :: compress r rs

def scan (q : Sector) : List Sector → Option ℤ
  | [] => some 0
  | r :: rs => if allowed q r then (scan r rs).map (jump q r + ·) else none

theorem scan_compress (q : Sector) (qs : List Sector) :
    scan q (compress q qs) = scan q qs := by
  induction qs generalizing q with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : q = r
    · subst q
      rw [compress, ite_eq_left rfl, ih, scan]
      cases r <;> simp [allowed, jump]
    · rw [compress, ite_eq_right h, scan, ih, scan]

noncomputable def phase (x : ℂ) : List ℂ → ℝ
  | [] => 0
  | y :: ys => (y / x).arg + phase y ys

theorem phase_eq {x : ℂ} {xs : List ℂ} {n : ℤ}
    (h : ∀ z ∈ x :: xs, OffAxes z) (s : scan (sector x) (xs.map sector) = some n) :
    phase x xs = (xs.getLastD x).arg - x.arg + (n : ℝ) * (2 * π) := by
  induction xs generalizing x n with
  | nil =>
    simp only [List.map_nil, scan, Option.some.injEq] at s
    subst n
    simp [phase]
  | cons y ys ih =>
    rw [List.map_cons, scan] at s
    split at s
    · rename_i ok
      cases e : scan (sector y) (ys.map sector) with
      | none => simp [e] at s
      | some k =>
        simp only [e, Option.map_some, Option.some.injEq] at s
        subst n
        rw [phase, edge (h x (by simp)) (h y (by simp)) ok,
          ih (fun z hz => h z (.tail _ hz)) e, List.getLastD_cons, Int.cast_add]
        ring
    · contradiction

/-- Successive quadrant changes after the initial B, on both refined grids. -/
def itinerary : List Sector :=
  [A, D, C, B, A, D, C, B, A, B, C, B, A, D, C, B, A, D, C,
   B, A, D, C, B, A, D, C, D, A, B, C, D, A, B, C, D, A, B,
   C, D, A, B, C, D, A, B, C, D, A, B, C, D, A, B, C, B]

theorem count : scan B itinerary = some 1 := by decide

theorem reverse_count : scan B (B :: itinerary).reverse.tail = some (-1) := by decide

theorem phase_one {x : ℂ} {xs : List ℂ} (closed : xs.getLastD x = x)
    (h : ∀ z ∈ x :: xs, OffAxes z) (start : sector x = B)
    (trace : compress B (xs.map sector) = itinerary) :
    phase x xs = 2 * π := by
  have s : scan (sector x) (xs.map sector) = some 1 := by
    rw [start, ← scan_compress, trace, count]
  rw [phase_eq h s, closed]
  simp

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- A condition on the whole arc, including its interior. -/
def Safe (γ : I → Angle) (t u : I) : Prop :=
  t ≤ u ∧ ∀ s ∈ Set.Icc t u, γ s ≠ γ t + (π : Angle)

private theorem short {f : C(I, ℝ)} {t u : I}
    (h : Safe (fun s => (f s : Angle)) t u) :
    -π < f u - f t ∧ f u - f t ≤ π := by
  constructor
  · by_contra! bad
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' h.1 f.continuous.continuousOn
      (show f t - π ∈ Set.Icc (f u) (f t) from ⟨by linarith, by linarith [Real.pi_pos]⟩)
    apply h.2 s hs
    dsimp only
    rw [he, Angle.coe_sub, Angle.sub_coe_pi_eq_add_coe_pi]
  · by_contra! bad
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc h.1 f.continuous.continuousOn
      (show f t + π ∈ Set.Icc (f t) (f u) from ⟨by linarith [Real.pi_pos], by linarith⟩)
    apply h.2 s hs
    dsimp only
    rw [he, Angle.coe_add]

private theorem telescope (z : I → ℂ) (f : C(I, ℝ)) {t : I} {ts : List I}
    (samples : ∀ s ∈ t :: ts, OffAxes (z s) ∧ ((z s).arg : Angle) = f s)
    (safe : (t :: ts).IsChain (Safe fun s => (f s : Angle))) :
    phase (z t) (ts.map z) = f (ts.getLastD t) - f t := by
  induction ts generalizing t with
  | nil => simp [phase]
  | cons u us ih =>
    obtain ⟨a, b⟩ := List.isChain_cons_cons.mp safe
    obtain ⟨ht, et⟩ := samples t (by simp)
    obtain ⟨hu, eu⟩ := samples u (by simp)
    have nt : z t ≠ 0 := fun e => ht.1 (by rw [e]; rfl)
    have nu : z u ≠ 0 := fun e => hu.1 (by rw [e]; rfl)
    rw [List.map_cons, phase, ih (fun s hs => samples s (.tail _ hs)) b,
      List.getLastD_cons, Complex.arg_coe_angle_eq_iff_eq_toReal.mp
        (Complex.arg_div_coe_angle nu nt), eu, et, ← Angle.coe_sub,
      Angle.toReal_coe_eq_self_iff.mpr (short a)]
    ring

/-- The sampled count lifts to the loop when each arc avoids its initial antipode. -/
theorem winding_one {x : AddCircle (2 * π)} (γ : Path x x) (z : I → ℂ) (ts : List I)
    (last : ts.getLastD 0 = 1) (closed : z 1 = z 0)
    (samples : ∀ s ∈ 0 :: ts, OffAxes (z s) ∧ ((z s).arg : Angle) = γ s)
    (start : sector (z 0) = B) (trace : compress B ((ts.map z).map sector) = itinerary)
    (safe : (0 :: ts).IsChain (Safe γ)) :
    AddCircle.windingNumber (.of (.mk γ)) = 1 := by
  obtain ⟨f, hf, _⟩ := (AddCircle.isCoveringMap_coe (2 * π)).exists_path_lifts
    γ.toContinuousMap (z 0).arg (samples 0 (by simp)).2.symm
  have eq : (fun s => (f s : Angle)) = ⇑γ := hf
  have hs : ∀ s ∈ 0 :: ts, OffAxes (z s) ∧ ((z s).arg : Angle) = f s :=
    fun s h => ⟨(samples s h).1, (samples s h).2.trans (congrFun eq s).symm⟩
  have hp := telescope z f hs (by rw [eq]; exact safe)
  have axes : ∀ w ∈ z 0 :: ts.map z, OffAxes w := by
    rw [← List.map_cons]
    intro w hw
    obtain ⟨s, h, rfl⟩ := List.mem_map.mp hw
    exact (samples s h).1
  rw [phase_one (by rw [List.getLastD_map, last, closed]) axes start trace, last] at hp
  apply Int.cast_injective (α := ℝ)
  rw [AddCircle.windingNumber_eq_div γ f hf, ← hp, div_self Real.two_pi_pos.ne', Int.cast_one]

/-- An integer number of turns can disappear at every point of a uniform grid. -/
theorem aliasing (x : ℝ) (n : ℤ) :
    AddCircle.windingNumber (.of (.mk (AddCircle.zsmulLoop (2 * π) x n))) = n ∧
    ∀ t : I, ∀ k : ℤ, (n : ℝ) * t.val = k →
      AddCircle.zsmulLoop (2 * π) x n t = (x : AddCircle (2 * π)) := by
  refine ⟨AddCircle.windingNumber_zsmulLoop _ _, ?_⟩
  intro t k h
  rw [AddCircle.zsmulLoop_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul,
    ← mul_assoc, h, ← zsmul_eq_mul,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, zero_add]

end GororobaMath.Cataldo.Winding
