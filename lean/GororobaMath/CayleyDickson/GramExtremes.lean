-- SPDX-License-Identifier: Apache-2.0
module

public import GororobaMath.CayleyDickson.GramGap

/-!
# Extreme eigenvalues of the mixed Gram blocks

At ambient dimension D = 2m+2 with m at least 3, every eigenvalue of the
sum channel lies in [-(m-3)/2, m-3] and every eigenvalue of the difference
channel in [-(m-1)/2, m-1]. The mixed block 2A-1 then has its spectrum in
[-(D/2-3), D-9]. Bounds are stated on 2l, so no division enters. The label
of a block is the nonzero index whose XOR pairs form its coordinates; it
names blocks in these docstrings and enters no statement.
-/
@[expose] public section
namespace CayleyDickson.GramGap

open Std Lean.Grind

section Bounds

variable {R I : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

private theorem zeroOfMul (a b : R) (h : a*b = 0) (p : b ≠ 0) : a = 0 := by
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

/-- Every eigenvalue l/q of f satisfies -c ≤ 2l/q and l/q ≤ c. -/
def Within (c : R) (f : Op I R) : Prop :=
  ∀ (q l : R) (v : I → R), 0 < q → (∃ i, v i ≠ 0) →
    (∀ i, q*f v i = l*v i) → -(c*q) ≤ 2*l ∧ l ≤ c*q

/-- The two roots of l*l - l*q = 2*m*q*q lie in [-m*q, 2*m*q]. -/
private theorem rootInterval (l q m : R) (h : l*l-l*q=2*m*q*q) (p : 0<q) (hm : 1 ≤ m) :
    -(m*q) ≤ l ∧ l ≤ 2*m*q := by
  have aux (a b : R) (ha : 0 < a) (hb : 0 < b) := OrderedRing.mul_pos ha hb
  have mq := OrderedRing.mul_nonneg (show 0 ≤ m-1 by grind) (show 0 ≤ q by grind)
  have mqq := OrderedRing.mul_nonneg mq (show 0 ≤ m*q by grind)
  refine ⟨?_,?_⟩
  · apply Classical.byContradiction; intro e
    have := aux (-l-m*q) (-l+m*q+q) (by grind) (by grind)
    clear aux
    grind
  · apply Classical.byContradiction; intro e
    have := aux (l-2*m*q) (l+2*m*q-q) (by grind) (by grind)
    clear aux
    grind

theorem zeroWithin {c : R} (hc : 0 ≤ c) : Within c (fun (_ : I → R) _ => 0) := by
  intro q l v hq hn eq
  obtain ⟨i,hi⟩ := hn
  have := zeroOfMul l (v i) (by have := eq i; grind) hi
  have := OrderedRing.mul_nonneg hc (show 0 ≤ q by grind)
  grind

theorem completeWithin {m : R} {s : (I → R) → R} (hm : 3 ≤ m) (hs : Mass m s) :
    Within (m-1) (complete s) := by
  intro q l v hq hn eq
  have := completeSpectrum hs q l v hn eq
  have := OrderedRing.mul_nonneg (show 0 ≤ m-3 by grind) (show 0 ≤ q by grind)
  grind

/-- Doubling a channel doubles its interval. -/
theorem copyWithin {c e : R} {f : Op I R} (hc : 0 ≤ c) (he : e = 1 ∨ e = -1)
    (hf : Within c f) : Within (2*c) (copy f e) := by
  intro q l v hq hn eq
  have cq := OrderedRing.mul_nonneg hc (show 0 ≤ q by grind)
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
    apply zeroOfMul l (v j) _ hj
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

/-- The bordered channel maps the interval of width m-1 to that of 2m. -/
theorem borderWithin {m : R} {f : Op I R} {s : (I → R) → R}
    (hm : 1 ≤ m) (hs : Mass m s) (hf : Within (m-1) f) :
    Within (2*m) (border f s) := by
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
        have h := zeroOfMul (l-q) (u i) (by have := sum i; grind) hu
        grind
    · have center : q*s u = l*v none := eq none
      have h₁ := hs u (l-q) (2*q*v none) sum
      have h₂ : (l-q)*(q*s u) = q*(m*(2*q*v none)) := by
        have h₃ := congrArg (fun t => q*t) h₁
        grind
      rw [center] at h₂
      have h₄ := zeroOfMul (l*l-l*q-2*m*q*q) (v none) (by grind) hz
      have := rootInterval l q m (by grind) hq hm
      grind

/-- The blocks of `Blocks` whose central labels have at least three
representatives. At D = 2^n a central label has D/2-1 of them: one at D = 4,
which is `first`, and at least three from D = 8 on. The value two occurs at no
power of two, and the intervals fail there: the step above complete s with
two representatives gives the sum channel the eigenvalue -2 at m = 5. -/
inductive DeepBlocks : (I : Type) → R → ((I → R) → R) → Op I R → Op I R → Prop where
  | first : DeepBlocks Unit 1 (fun v => v ()) (fun _ _ => 0) (fun _ _ => 0)
  | central {J : Type} {m : R} {s : (J → R) → R} (hm : 3 ≤ m) (hs : Mass m s) :
      DeepBlocks J m s (fun _ _ => 0) (complete s)
  | step {J : Type} {m : R} {s : (J → R) → R} {a b : Op J R}
      (h : DeepBlocks J m s a b) (z : Bool) :
      DeepBlocks (Next J) (2*m+1) (total s)
        (copy (if z then b else a) (if z then 1 else -1))
        (border (if z then a else b) s)

theorem DeepBlocks.blocks {m : R} {s : (I → R) → R} {a b : Op I R} (h : DeepBlocks I m s a b) :
    Blocks I m s a b := by
  induction h with
  | first => exact .first
  | central hm hs => exact .central (by grind) hs
  | step _ z ih => exact .step ih z

theorem channelExtremes {m : R} {s : (I → R) → R} {a b : Op I R} (h : DeepBlocks I m s a b) :
    Within (m-1) a ∧ Within (m-1) b ∧ (3 ≤ m → Within (m-3) a) := by
  induction h with
  | first => exact ⟨zeroWithin (by grind), zeroWithin (by grind), fun h => absurd h (by grind)⟩
  | central hm hs =>
    exact ⟨zeroWithin (by grind), completeWithin hm hs, fun _ => zeroWithin (by grind)⟩
  | @step J n t f g ht z ih =>
    obtain ⟨ha,hb,_⟩ := ih
    obtain ⟨hm,hs,_,_⟩ := allLevels ht.blocks
    have tight : Within (2*(n-1)) (copy (if z then g else f) (if z then 1 else -1)) := by
      cases z
      · exact copyWithin (by grind) (.inr rfl) ha
      · exact copyWithin (by grind) (.inl rfl) hb
    have wide : Within (2*n) (border (if z then f else g) t) := by
      cases z
      · exact borderWithin hm hs hb
      · exact borderWithin hm hs ha
    refine ⟨?_, by rwa [show 2*n+1-1 = 2*n by grind], fun _ => by rwa [show 2*n+1-3 = 2*(n-1) by grind]⟩
    intro q l v hq hn eq
    have := tight q l v hq hn eq
    grind

/-- Dimension D = 2m+2 at least 8: a mixed block has its spectrum in [-(D/2-3), D-9]. -/
theorem mixedExtremes {m : R} {s : (I → R) → R} {a b : Op I R} (hm : 3 ≤ m)
    (h : DeepBlocks I m s a b) (v : I → R) (hn : ∃ i, v i ≠ 0)
    (l : R) (eq : ∀ i, 2*a v i - v i = l*v i) :
    -(m-2) ≤ l ∧ l ≤ 2*m-7 := by
  have := (channelExtremes h).2.2 hm 2 (l+1) v (by grind) hn (by intro i; have := eq i; grind)
  grind

/-- The block `step (central) true` over a central block of mass n attains the
upper end 2(2n+1)-7 = D-9 on the vector (1,1,0). By the label convention above it
is the block of t = D/2+D/4; no theorem here ties it to the tower. The index type
is nonempty and D = 4n+4 is at least 16; at D = 8 both ends equal -1, which
`lowerAttained 0` attains. -/
theorem upperAttained [Nonempty I] {n : R} {s : (I → R) → R} (hn : 3 ≤ n) (hs : Mass n s) :
    ∃ (a b : Op (Next I) R) (v : Next I → R),
      DeepBlocks (Next I) (2*n+1) (total s) a b ∧ (∃ x, v x ≠ 0) ∧
      ∀ x, 2*a v x - v x = (2*(2*n+1)-7)*v x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨_, _, fun y => if y = none then 0 else 1, .step (.central hn hs) true,
    ⟨some (false,i), by simp only [reduceCtorEq, ite_false]; grind⟩, ?_⟩
  intro x
  have := hs (fun _ => 1+1*1) 1 2 (by intro; grind)
  match x with
  | none => simp only [copy, ite_true]; grind
  | some (b,i) =>
    cases b <;> simp only [copy, complete, reduceCtorEq, Bool.false_eq_true, ite_false, ite_true] <;> grind

end Bounds

section Attained

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- The pair (v, e v) with zero center. -/
def pairVector {I : Type} (e : R) (v : I → R) : Next I → R
  | none => 0
  | some (b,i) => if b then e*v i else v i

/-- At every level k some label attains the lower end of the difference channel. -/
theorem differenceLower (k : Nat) :
    ∃ (I : Type) (m : R) (s : (I → R) → R) (a b : Op I R) (v : I → R),
      DeepBlocks I m s a b ∧ m + 1 = 2^(k+1) ∧ (∃ i, v i ≠ 0) ∧
      (∀ (c : R) (w : I → R), s (fun j => c*w j) = c*s w) ∧
      (∀ (c : R) (w : I → R) (i : I), b (fun j => c*w j) i = c*b w i) ∧
      ∀ i, 2*b v i = -(m-1)*v i := by
  induction k with
  | zero =>
    exact ⟨Unit, 1, _, _, _, fun _ => 1, .first, by grind, ⟨(), by grind⟩,
      by intro c w; rfl, by intro c w i; grind, by intro i; grind⟩
  | succ k ih =>
    obtain ⟨I,m,s,a,b,v,h,hm,⟨i,hi⟩,hs,hb,eq⟩ := ih
    refine ⟨Next I, 2*m+1, _, _, _, pairVector (-1) v, .step h false, by grind,
      ⟨some (false,i), by simpa [pairVector] using hi⟩, ?_, ?_, ?_⟩
    · intro c w
      simp only [total, hs]
      grind
    · intro c w x
      match x with
      | none =>
        have := hs c (fun i => w (some (false,i)) + w (some (true,i)))
        simp only [border]
        rw [← this]
        congr 1
        funext j
        grind
      | some (z,j) =>
        have := hb c (fun j => w (some (false,j)) - w (some (true,j))) j
        have e : (fun j => c*w (some (false,j)) - c*w (some (true,j))) =
            fun j => c*(w (some (false,j)) - w (some (true,j))) := by funext j; grind
        simp only [border, Bool.false_eq_true, ite_false, e, this]
        grind
    · intro x
      match x with
      | none =>
        have := hs 0 v
        have e : (fun i => pairVector (-1) v (some (false,i)) + pairVector (-1) v (some (true,i))) =
            fun i => 0*v i := by funext j; simp only [pairVector, Bool.false_eq_true, ite_false, ite_true]; grind
        simp only [border, e, this]
        simp only [pairVector]
        grind
      | some (z,j) =>
        have := hb 2 v j
        have := eq j
        have e : (fun i => pairVector (-1) v (some (false,i)) - pairVector (-1) v (some (true,i))) =
            fun i => 2*v i := by funext j; simp only [pairVector, Bool.false_eq_true, ite_false, ite_true]; grind
        simp only [border, Bool.false_eq_true, ite_false, e]
        cases z <;> simp only [pairVector, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;> grind

/-- At every D = 2m+2 = 2^(k+3) some mixed block 2a-1 attains the lower end -(m-2) = -(D/2-3). -/
theorem lowerAttained (k : Nat) :
    ∃ (I : Type) (m : R) (s : (I → R) → R) (a b : Op I R) (v : I → R),
      DeepBlocks I m s a b ∧ m + 1 = 2^(k+2) ∧ (∃ i, v i ≠ 0) ∧
      ∀ i, 2*a v i - v i = -(m-2)*v i := by
  obtain ⟨I,m,s,a,b,v,h,hm,⟨i,hi⟩,_,hb,eq⟩ := differenceLower (R := R) k
  refine ⟨Next I, 2*m+1, _, _, _, pairVector 1 v, .step h true, by grind,
    ⟨some (false,i), by simpa [pairVector] using hi⟩, ?_⟩
  intro x
  match x with
  | none => simp only [copy, pairVector]; grind
  | some (z,j) =>
    have := hb 2 v j
    have := eq j
    have e : (fun j => pairVector 1 v (some (false,j)) + 1*pairVector 1 v (some (true,j))) =
        fun j => 2*v j := by funext j; simp only [pairVector, Bool.false_eq_true, ite_false, ite_true]; grind
    simp only [copy, ite_true, e]
    cases z <;> simp only [pairVector, Bool.false_eq_true, ite_false, ite_true] <;> grind

end Attained

end CayleyDickson.GramGap
