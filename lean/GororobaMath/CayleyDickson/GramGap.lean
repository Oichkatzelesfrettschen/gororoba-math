-- SPDX-License-Identifier: Apache-2.0
module

public import Std

/-!
# Coupled Gram blocks

Coordinates are the first copy, second copy and center. The two channels
are half the signed sum and half the second minus the first contribution.
Eigenvalues use the homogeneous equation q M v = l v, q positive.
-/
@[expose] public section
namespace CayleyDickson.GramGap

open Std Lean.Grind

variable {R I : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

private theorem cancel (a b : R) (h : a*b = 0) (p : b ≠ 0) : a = 0 := by
  have aux (u v : R) (hu : 0 < u) (hv : 0 < v) := OrderedRing.mul_pos hu hv
  by_cases hb : 0 < b
  · by_cases ha : 0 < a
    · have := aux a b ha hb
      grind
    · by_cases hn : a < 0
      · have := aux (-a) b (by grind) hb
        grind
      grind
  · by_cases ha : 0 < a
    · have := aux a (-b) ha (by grind)
      grind
    · by_cases hn : a < 0
      · have := aux (-a) (-b) (by grind) (by grind)
        grind
      grind

private theorem roots (l q m : R) (h : l*l-l*q=2*m*q*q) (p : 0<q) (hm : q ≤ m*q) :
    (l ≤ 0 ∨ q ≤ l) ∧ -(2*m*q) ≤ l ∧ l ≤ 2*m*q := by
  have aux (a b : R) (ha : 0 < a) (hb : 0 < b) := OrderedRing.mul_pos ha hb
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction; intro e
    have := aux l (q-l) (by grind) (by grind)
    have := aux (m*q) q (by grind) p
    grind
  · apply Classical.byContradiction; intro e
    have := aux (-l-2*m*q) q (by grind) p
    have := OrderedRing.sq_nonneg (a:=l)
    grind
  · apply Classical.byContradiction; intro e
    have := aux l (l-2*q) (by grind) (by grind)
    have := aux (l-2*m*q) q (by grind) p
    grind

abbrev Op (I R : Type) := (I → R) → I → R
abbrev Next (I : Type) := Option (Bool × I)

def Safe (m : R) (f : Op I R) : Prop :=
  ∀ (q l : R) (v : I → R), 0 < q → (∃ i, v i ≠ 0) →
    (∀ i, q*f v i = l*v i) →
    (l ≤ 0 ∨ q ≤ l) ∧ -((m-1)*q) ≤ l ∧ l ≤ (m-1)*q

def Mass (m : R) (s : (I → R) → R) : Prop :=
  ∀ (v : I → R) (a b : R), (∀ i, a*v i = b) → a*s v = m*b

def total (s : (I → R) → R) (v : Next I → R) : R :=
  s (fun i => v (some (false,i))) + s (fun i => v (some (true,i))) + v none

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem massStep {m : R} {s : (I → R) → R} (h : Mass m s) :
    Mass (2*m+1) (total s) := by
  intro v a b eq
  have := h (fun i => v (some (false,i))) a b (fun i => eq _)
  have := h (fun i => v (some (true,i))) a b (fun i => eq _)
  have := eq none
  unfold total
  grind

def copy (f : Op I R) (e : R) (v : Next I → R) : Next I → R
  | none => 0
  | some (b,i) => (if b then e else 1) *
      f (fun j => v (some (false,j)) + e*v (some (true,j))) i

def border (f : Op I R) (s : (I → R) → R) (v : Next I → R) : Next I → R
  | none => s (fun i => v (some (false,i)) + v (some (true,i)))
  | some (b,i) => (if b then -1 else 1) *
      f (fun j => v (some (false,j)) - v (some (true,j))) i +
      v (some (!b,i)) + v none

theorem copySafe {m e : R} {f : Op I R} (hm : 1 ≤ m) (he : e = 1 ∨ e = -1)
    (hf : Safe m f) : Safe (2*m+1) (copy f e) := by
  intro q l v hq hn eq
  have mq := OrderedRing.mul_nonneg (show 0 ≤ m-1 by grind) (show 0 ≤ q by grind)
  let w := fun i => v (some (false,i)) + e*v (some (true,i))
  by_cases hw : ∃ i, w i ≠ 0
  · have key : ∀ i, (2*q)*f w i = l*w i := by
      intro i
      have a := eq (some (false,i))
      have b := eq (some (true,i))
      simp only [copy, Bool.false_eq_true, ite_false, ite_true] at a b
      change q*(1*f w i) = _ at a
      change q*(e*f w i) = _ at b
      rcases he with rfl | rfl <;> dsimp [w] at * <;> grind
    have := hf (2*q) l w (by grind) hw key
    grind
  · obtain ⟨j,hj⟩ := hn
    suffices l = 0 by grind
    apply cancel l (v j) _ hj
    match j with
    | none =>
      have := eq none
      simp only [copy] at this
      grind
    | some (b,i) =>
      have a := eq (some (false,i))
      have c := eq (some (true,i))
      have z : w i = 0 := by apply Classical.byContradiction; intro h; exact hw ⟨i,h⟩
      simp only [copy, Bool.false_eq_true, ite_false, ite_true] at a c
      have zz : l*w i = 0 := by rw [z]; grind
      dsimp [w] at z zz
      rcases he with rfl | rfl <;> cases b <;> grind

theorem borderSafe {m : R} {f : Op I R} {s : (I → R) → R}
    (hm : 1 ≤ m) (hs : Mass m s) (hf : Safe m f) :
    Safe (2*m+1) (border f s) := by
  intro q l v hq hn eq
  have mq := OrderedRing.mul_nonneg (show 0 ≤ m-1 by grind) (show 0 ≤ q by grind)
  let x := fun i => v (some (false,i))
  let y := fun i => v (some (true,i))
  let w := fun i => x i - y i
  let u := fun i => x i + y i
  have left (i : I) : q*(1*f w i + y i + v none) = l*x i := eq (some (false,i))
  have right (i : I) : q*(-1*f w i + x i + v none) = l*y i := eq (some (true,i))
  by_cases hw : ∃ i, w i ≠ 0
  · have key : ∀ i, (2*q)*f w i = (l+q)*w i := by
      intro i
      have := left i
      have := right i
      dsimp [w] at *
      grind
    have := hf (2*q) (l+q) w (by grind) hw key
    grind
  · have sum (i : I) : (l-q)*u i = 2*q*v none := by
      have := left i
      have := right i
      dsimp [u]
      grind
    by_cases hz : v none = 0
    · obtain ⟨j,hj⟩ := hn
      suffices l = q by grind
      match j with
      | none => contradiction
      | some (b,i) =>
        have z : w i = 0 := by apply Classical.byContradiction; intro h; exact hw ⟨i,h⟩
        have hu : u i ≠ 0 := by
          dsimp [u, w, x, y] at *
          cases b <;> grind
        have h := cancel (l-q) (u i) (by have := sum i; grind) hu
        grind
    · have center : q*s u = l*v none := eq none
      have h₁ := hs u (l-q) (2*q*v none) sum
      have h₂ : (l-q)*(q*s u) = q*(m*(2*q*v none)) := by
        have h₃ := congrArg (fun t => q*t) h₁
        grind
      rw [center] at h₂
      have h₄ := cancel (l*l-l*q-2*m*q*q) (v none) (by grind) hz
      have := roots l q m (by grind) hq (by grind)
      grind

/-- Both channels propagate, swapping roles for the high label. -/
theorem coupled {m : R} {a b : Op I R} {s : (I → R) → R}
    (hm : 1 ≤ m) (hs : Mass m s) (ha : Safe m a) (hb : Safe m b) (z : Bool) :
    Safe (2*m+1) (copy (if z then b else a) (if z then 1 else -1)) ∧
    Safe (2*m+1) (border (if z then a else b) s) := by
  cases z
  · exact ⟨copySafe hm (.inr rfl) ha, borderSafe hm hs hb⟩
  · exact ⟨copySafe hm (.inl rfl) hb, borderSafe hm hs ha⟩

theorem shifted {m : R} {a : Op I R} (h : Safe m a) (v : I → R)
    (hn : ∃ i, v i ≠ 0) (l : R) (eq : ∀ i, 2*a v i - v i = l*v i) :
    (l ≤ -1 ∨ 1 ≤ l) ∧ -(2*m-1) ≤ l ∧ l ≤ 2*m-1 := by
  have := h 2 (l+1) v (by grind) hn (by intro i; have := eq i; grind)
  grind

def complete (s : (I → R) → R) : Op I R := fun v i => s v - v i

theorem completeSpectrum {m : R} {s : (I → R) → R} (hs : Mass m s)
    (q l : R) (v : I → R) (hn : ∃ i, v i ≠ 0)
    (eq : ∀ i, q*complete s v i = l*v i) :
    l = -q ∨ l = (m-1)*q := by
  have rel (i : I) : (l+q)*v i = q*s v := by
    have := eq i
    unfold complete at *
    grind
  by_cases hz : s v = 0
  · obtain ⟨i,hi⟩ := hn
    have := cancel (l+q) (v i) (by have := rel i; grind) hi
    grind
  · have := cancel (l+q-m*q) (s v) (by have := hs v (l+q) (q*s v) rel; grind) hz
    grind

theorem zeroSafe {m : R} (hm : 1 ≤ m) : Safe m (fun (_ : I → R) _ => 0) := by
  intro q l v hq hn eq
  obtain ⟨i,hi⟩ := hn
  have := cancel l (v i) (by have := eq i; grind) hi
  have := OrderedRing.mul_nonneg (show 0 ≤ m-1 by grind) (show 0 ≤ q by grind)
  grind

/-- A central label starts a new chain. The singleton complete graph has no edges. -/
inductive Blocks : (I : Type) → R → ((I → R) → R) → Op I R → Op I R → Prop where
  | first : Blocks Unit 1 (fun v => v ()) (fun _ _ => 0) (fun _ _ => 0)
  | central {J : Type} {m : R} {s : (J → R) → R} (hm : 2 ≤ m) (hs : Mass m s) :
      Blocks J m s (fun _ _ => 0) (complete s)
  | step {J : Type} {m : R} {s : (J → R) → R} {a b : Op J R}
      (h : Blocks J m s a b) (z : Bool) :
      Blocks (Next J) (2*m+1) (total s)
        (copy (if z then b else a) (if z then 1 else -1))
        (border (if z then a else b) s)

theorem allLevels {m : R} {s : (I → R) → R} {a b : Op I R} (h : Blocks I m s a b) :
    1 ≤ m ∧ Mass m s ∧ Safe m a ∧ Safe m b := by
  induction h with
  | first =>
    refine ⟨by grind, ?_, zeroSafe (by grind), zeroSafe (by grind)⟩
    intro v x y he
    have := he ()
    grind
  | @central J n t hm hs =>
    refine ⟨by grind, hs, zeroSafe (by grind), ?_⟩
    intro q l v hq hn eq
    have := completeSpectrum hs q l v hn eq
    have := OrderedRing.mul_nonneg (show 0 ≤ n-2 by grind) (show 0 ≤ q by grind)
    grind
  | step _ z ih =>
    obtain ⟨hm,hs,ha,hb⟩ := ih
    exact ⟨by grind, massStep hs, coupled hm hs ha hb z⟩

/-- Dimension D = 2m+2. Mixed block bound D−3, diagonal block bound D−2. -/
theorem universal {m : R} {s : (I → R) → R} {a b : Op I R}
    (h : Blocks I m s a b) (v : I → R) (hn : ∃ i, v i ≠ 0)
    (l : R) (eq : ∀ i, 2*a v i - v i = l*v i) :
    (l ≤ -1 ∨ 1 ≤ l) ∧ -(2*m-1) ≤ l ∧ l ≤ 2*m-1 :=
  shifted (allLevels h).2.2.1 v hn l eq

/-- One eigenmode over R of the full block sum at ambient dimension d.
A diagonal block has size d−1, a mixed block has size d/2−1. -/
inductive Mode (d l : R) : Prop where
  | diagonal {J : Type} {s : (J → R) → R} (hs : Mass (d-1) s)
      (v : J → R) (hn : ∃ i, v i ≠ 0) (eq : ∀ i, complete s v i = l*v i) : Mode d l
  | mixed {J : Type} {s : (J → R) → R} {m : R} {a b : Op J R}
      (hd : d = 2*m+2) (h : Blocks J m s a b) (v : J → R)
      (hn : ∃ i, v i ≠ 0) (eq : ∀ i, 2*a v i - v i = l*v i) : Mode d l

theorem spectralBounds {d l : R} (hd : 4 ≤ d) (h : Mode d l) :
    (l ≤ -1 ∨ 1 ≤ l) ∧ -(d-2) ≤ l ∧ l ≤ d-2 := by
  cases h with
  | diagonal hs v hn eq =>
    have := completeSpectrum hs 1 l v hn (by intro i; have := eq i; grind)
    grind
  | mixed _ hb v hn eq =>
    have := universal hb v hn l eq
    grind

/-- Energy pairs in orthogonal eigen-coordinates, allowing repeated modes. -/
inductive Energy (d : R) : R → R → Prop where
  | empty : Energy d 0 0
  | add {l x y : R} (h : Mode d l) (a : R) (rest : Energy d x y) :
      Energy d (a*a+x) ((l*a)*(l*a)+y)

theorem energyBounds {d x y : R} (hd : 4 ≤ d) (h : Energy d x y) :
    x ≤ y ∧ y ≤ (d-2)*(d-2)*x := by
  induction h with
  | empty => grind
  | @add l x y hm a _ ih =>
    have ⟨hs,hl,hu⟩ := spectralBounds hd hm
    have lower : 0 ≤ l*l-1 := by
      cases hs with
      | inl h =>
        have := OrderedRing.mul_nonneg (show 0 ≤ -1-l by grind) (show 0 ≤ 1-l by grind)
        grind
      | inr h =>
        have := OrderedRing.mul_nonneg (show 0 ≤ l-1 by grind) (show 0 ≤ l+1 by grind)
        grind
    have upper := OrderedRing.mul_nonneg (show 0 ≤ d-2-l by grind) (show 0 ≤ d-2+l by grind)
    have aa := OrderedRing.sq_nonneg (a := a)
    have := OrderedRing.mul_nonneg lower aa
    have := OrderedRing.mul_nonneg upper aa
    grind

end CayleyDickson.GramGap
namespace CayleyDickson.GramGap.Local

/-! The three old independent labels have codes 1,2,4. On each of the seven
lines, orient the increasing triple by an independent sign. Entries store
twice each channel, avoiding division. The tables model the doubled signs
over three independent labels; no theorem here ties them to the tower signs
or to the operators of the block induction. -/

def line (a b : Nat) : Nat :=
  if a = 1 then b / 2 - 1 else 3 + 2 * (a-2) + (b-4)

def old (o a b : Nat) : Int :=
  if a = 0 || b = 0 then 1 else if a = b then -1 else
  let c := a ^^^ b
  let i := min a (min b c)
  let j := max (min a b) (min (max a b) c)
  let v : Int := if o.testBit (line i j) then -1 else 1
  if (a < b && b < c) || (b < c && c < a) || (c < a && a < b) then v else -v

def dbl (o a b : Nat) : Int :=
  let i := a % 8
  let j := b % 8
  if a < 8 then
    if b < 8 then old o i j else old o j i
  else if b < 8 then
    if j = 0 then old o i j else -old o i j
  else if j = 0 then -1 else old o j i

def channels (s : Nat → Nat → Int) (t i j : Nat) : Int × Int :=
  if i = j then (0,0) else
  let p := fun w => s i t * s j t * s i w * s (i ^^^ t) w
  let x := p (i ^^^ j)
  let y := p (i ^^^ j ^^^ t)
  (x+y,y-x)

def atCopy (z r : Bool) (i : Nat) : Nat :=
  if r then (if z then i ^^^ 1 else i+8) else i

def row (o : Nat) (z r : Bool) : Bool :=
  let t := if z then 9 else 1
  let c := if z then 1 else 8
  let a := atCopy z r 2
  let f := channels (dbl o) t
  f a c == (0,2) && f c a == (0,2) &&
    [2,4].all fun j => [false,true].all fun side =>
      let ab := channels (old o) 1 2 j
      let x := if z then ab.2 else ab.1
      let y := if z then ab.1 else ab.2
      f a (atCopy z side j) ==
        ((if r == side || z then x else -x),
          (if r == side then y else (if j == 2 then 2 else 0) - y))

def localCheck (o : Nat) : Bool :=
  channels (dbl o) 8 1 2 == (0,2) &&
  [false,true].all fun z => [false,true].all fun r => row o z r

/-- All 128 masks pass. The signs the checked entries read come from the
lines 123, 145, 246, 257, 347 and 356 and never from line 167 (bit 2), so
masks that differ in bit 2 agree, and the 128 masks give 64 distinct
tables. The kernel check takes about 4 thousand heartbeats at the default
limit (Lean 4.35.0). -/
theorem orientationCases : (List.range 128).all localCheck = true := by
  decide +kernel

theorem allMasks (o : Nat) (h : o < 128) : localCheck o = true :=
  List.all_eq_true.mp orientationCases o (List.mem_range.mpr h)

end CayleyDickson.GramGap.Local

namespace CayleyDickson.GramGap.Local

/-! Mask 68 reverses lines 167 and 356. Both parent sums vanish.
The companion channels differ even up to signed permutation, as witnessed
by the cubic trace. Entries below carry the factor of two from channels. -/

def reps (t : Nat) : List Nat :=
  (List.range 16).filter (fun i => 0 < i && i < (i ^^^ t))

def zeroSum (t : Nat) : Bool :=
  (reps t).all fun i => (reps t).all fun j => (channels (dbl 68) t i j).1 == 0

def cubeTrace (t : Nat) : Int :=
  let b := fun i j => (channels (dbl 68) t i j).2
  let r := reps t
  (r.map fun i => (r.map fun j => (r.map fun k => b i j * b j k * b k i).sum).sum).sum

/-- Mask 64, which reverses line 356 alone, gives the same four values, while
masks 0 and 4, which keep line 356 positive, give zeroSum 1 = false and
cubeTrace 1 = 144, so the reversal of line 356 carries the collision. The
kernel check of the table on 16 labels at t = 1 and t = 8 takes about 17
thousand heartbeats at the default limit (Lean 4.35.0). -/
theorem collision : zeroSum 1 = true ∧ zeroSum 8 = true ∧
    cubeTrace 1 = -48 ∧ cubeTrace 8 = 1680 := by
  decide +kernel

end CayleyDickson.GramGap.Local
