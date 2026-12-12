/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramTransition
public import GororobaMath.CayleyDickson.GramCrossing

/-!
# Directed edge records for the signed walk

The starting vertex and the labels are XOR forms. An assignment
preserves XOR, including when distinct forms have equal values.
-/

@[expose] public section

namespace CayleyDickson.Tower.Projection

variable {m n : ℕ}

def edges (t : Bool) (j : BitVec m) : List (BitVec m) → List (Edge (BitVec m))
  | [] => []
  | p :: w =>
    let b := if t then p ^^^ j else j
    (p, b, p ^^^ b) :: edges (!t) (p ^^^ j) w

theorem edges_consistent (t : Bool) (j : BitVec m) (w : List (BitVec m))
    (x : BitVec m → BitVec n) (hx : ∀ a b, x (a ^^^ b) = x a ^^^ x b) :
    ∀ e ∈ edges t j w, consistent x e := by
  induction w generalizing t j with
  | nil => simp [edges]
  | cons p w ih =>
    intro e h
    rw [edges, List.mem_cons] at h
    rcases h with rfl | h
    · exact hx _ _
    · exact ih _ _ e h

def polarity (s : Bool) : ℝ := if s then -1 else 1

theorem polarity_xor (s t : Bool) : polarity (s ^^ t) = polarity s * polarity t := by
  cases s <;> cases t <;> norm_num [polarity]

theorem walk_phase (t : Bool) (i : BitVec n) (j : BitVec m) (w : List (BitVec m))
    (x : BitVec m → BitVec n) (hx : ∀ a b, x (a ^^^ b) = x a ^^^ x b) :
    signedWalk t (x j) i (w.map x) =
      polarity (parity (phase x) (edges t j w)) * if i = x (finish j w) then 1 else 0 := by
  induction w generalizing j t with
  | nil => by_cases h : i = x j <;> simp [signedWalk, edges, parity, polarity, finish, h]
  | cons p w ih =>
    rw [List.map_cons, signedWalk, ← hx, ih, edges, parity, polarity_xor, mul_assoc, finish]
    congr 1
    cases t <;> simp [orient, sign, polarity, phase, hx, apply_ite Int.cast]

noncomputable def grow (t : Bool) (j : BitVec m) (w : List (BitVec m))
    {n : ℕ} (x : BitVec m → BitVec n) : List (BitVec m → Bool) → ℝ
  | [] => signedWalk t (x j) (x j) (w.map x)
  | r :: rows => grow t j w (extend x r) rows

theorem grow_phase (t : Bool) (j : BitVec m) (w : List (BitVec m))
    (hc : j = finish j w) (x : BitVec m → BitVec n)
    (hx : ∀ a b, x (a ^^^ b) = x a ^^^ x b) (rows : List (BitVec m → Bool))
    (hr : ∀ r ∈ rows, ∀ a b, r (a ^^^ b) = (r a ^^ r b)) :
    grow t j w x rows = polarity (lifted (edges t j w) x rows) := by
  induction rows generalizing n with
  | nil =>
    rw [grow, walk_phase t _ _ _ x hx, ite_eq_left (congrArg x hc), mul_one, lifted]
  | cons r rows ih =>
    rw [grow, lifted]
    apply ih
    · intro a b
      unfold extend
      rw [hx, hr r (by simp), BitVec.cons_xor_cons]
    · exact fun r h => hr r (by simp [h])

theorem walk_replay (t : Bool) (j : BitVec m) (w : List (BitVec m))
    (hc : j = finish j w) (rows : List (BitVec m → Bool))
    (hr : ∀ r ∈ rows, ∀ a b, r (a ^^^ b) = (r a ^^ r b)) :
    grow t j w (fun _ => 0#0) rows =
      polarity (replay (edges t j w) (fun _ => true) rows) := by
  let x := fun _ : BitVec m => 0#0
  have hx : ∀ a b, x (a ^^^ b) = x a ^^^ x b := fun _ _ => by simp [x]
  have hz (v : List (Edge (BitVec m))) : parity (phase x) v = false := by
    induction v with
    | nil => rfl
    | cons e v ih => rw [parity, ih]; rfl
  rw [grow_phase t j w hc x hx rows hr, replay_eq _ _ _ (edges_consistent t j w x hx),
    hz, Bool.false_xor]
  · rfl
  intro r hmem e he
  have heq := edges_consistent t j w id (fun _ _ => rfl) e he
  change e.2.2 = e.1 ^^^ e.2.1 at heq
  rw [heq, hr r hmem]

end CayleyDickson.Tower.Projection
