/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramWalk

/-!
# Dihedral invariance of paired signed traces

Move the starting vertex across the first edge when rotating a word.
Toggling every transpose costs the product of the individual skew signs.
Each sign occurs twice in a paired word.
-/

@[expose] public section

noncomputable section

namespace CayleyDickson.Tower

variable {n : ℕ}

def after (t : Bool) : List (BitVec n) → Bool
  | [] => t
  | _ :: w => after (!t) w

theorem after_length (t : Bool) (w : List (BitVec n)) :
    after t w = (t ^^ decide (w.length % 2 = 1)) := by
  induction w generalizing t with
  | nil => simp [after]
  | cons p w ih =>
    rw [after, ih, List.length_cons]
    by_cases h : w.length % 2 = 1
    · simp [h, show (w.length + 1) % 2 ≠ 1 by omega]
    · simp [h, show (w.length + 1) % 2 = 1 by omega]

theorem walk_last (t : Bool) (i j p : BitVec n) (w : List (BitVec n)) :
    signedWalk t j i (w ++ [p]) =
      signedWalk t j (p ^^^ i) w * orient (after t w) p (p ^^^ i) := by
  induction w generalizing t j with
  | nil =>
    by_cases h : i = p ^^^ j
    · subst i
      simp [signedWalk, after]
    · have h' : p ^^^ i ≠ j := fun e => h (by rw [← e, jump_twice])
      simp [signedWalk, h, h']
  | cons q w ih => rw [List.cons_append, signedWalk, ih, signedWalk, after, mul_assoc]

theorem orient_back (t : Bool) (p j : BitVec n) :
    orient (!t) p (p ^^^ j) = orient t p j := by
  cases t <;> simp [orient]

theorem walk_reverse (t : Bool) (j i : BitVec n) (w : List (BitVec n)) :
    signedWalk (after t w) i j w.reverse = signedWalk t j i w := by
  induction w generalizing t j with
  | nil => simp [signedWalk, eq_comm]
  | cons p w ih =>
    rw [List.reverse_cons, after, walk_last, ih, signedWalk]
    have ht : after (after (!t) w) w.reverse = !t := by
      simp only [after_length, List.length_reverse]
      cases t <;> cases decide (w.length % 2 = 1) <;> rfl
    rw [ht, orient_back, mul_comm]

def skew (p : BitVec n) : ℝ := if p = 0 then 1 else -1

theorem orient_toggle (t : Bool) (p j : BitVec n) :
    orient (!t) p j = skew p * orient t p j := by
  by_cases h : p = 0#n
  · subst p
    cases t <;> simp [orient, skew, sign]
  · cases t <;> cases hs : negSign n p j <;>
      simp [orient, skew, sign, negSign_xor_right, h, hs]

theorem walk_toggle (t : Bool) (j i : BitVec n) (w : List (BitVec n)) :
    signedWalk (!t) j i w = (w.map skew).prod * signedWalk t j i w := by
  induction w generalizing t j with
  | nil => simp [signedWalk]
  | cons p w ih =>
    rw [signedWalk, orient_toggle, ih, signedWalk, List.map_cons, List.prod_cons]
    ring

def loopSum (w : List (BitVec n)) := ∑ j, signedWalk false j j w

theorem loop_reverse (w : List (BitVec n)) (h : w.length % 2 = 0) :
    loopSum w.reverse = loopSum w := by
  exact Finset.sum_congr rfl fun j _ => by
    simpa [after_length, h] using walk_reverse false j j w

theorem loop_rotate (p : BitVec n) (w v : List (BitVec n))
    (h : (p :: w).Perm (v ++ v)) : loopSum (w ++ [p]) = loopSum (p :: w) := by
  have len := h.length_eq
  rw [List.length_cons, List.length_append] at len
  have hs (u : List (BitVec n)) : (u.map skew).prod * (u.map skew).prod = 1 := by
    induction u with
    | nil => simp
    | cons q u ih =>
      rw [List.map_cons, List.prod_cons, mul_mul_mul_comm, ih, mul_one]
      unfold skew
      split <;> norm_num
  have hp : ((p :: w).map skew).prod = 1 := by
    rw [(h.map skew).prod_eq, List.map_append, List.prod_append, hs]
  let s : Equiv.Perm (BitVec n) := ⟨fun j => p ^^^ j, fun j => p ^^^ j,
    jump_twice p, jump_twice p⟩
  unfold loopSum
  rw [← Equiv.sum_comp s]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq := walk_toggle false j j (p :: w)
  rw [hp, one_mul] at eq
  rw [← eq, signedWalk, walk_last]
  change signedWalk false (p ^^^ j) (p ^^^ (p ^^^ j)) w *
    orient (after false w) p (p ^^^ (p ^^^ j)) = _
  rw [jump_twice, after_length, show w.length % 2 = 1 by omega, mul_comm]
  rfl

theorem loop_cancel_boundary (p : BitVec n) (w v : List (BitVec n))
    (h : (p :: (w ++ [p])).Perm (v ++ v)) :
    loopSum (p :: (w ++ [p])) = loopSum w := by
  rw [← loop_rotate p (w ++ [p]) v h, List.append_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa using cancel_inside false p j j w []

end CayleyDickson.Tower
