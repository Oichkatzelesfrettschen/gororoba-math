/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Tower

/-!
# Projected transitions for signed walks

Each edge names the forms for the label, the sign argument and their XOR.
The state records precisely the forms whose low bits still vanish.
-/

@[expose] public section

namespace CayleyDickson.Tower

namespace Projection

variable {A : Type*} {n : ℕ}

def zeros (x : A → BitVec n) (a : A) : Bool := decide (x a = 0#n)

def advance (s r : A → Bool) (a : A) : Bool := s a && !r a

def extend (x : A → BitVec n) (r : A → Bool) (a : A) := BitVec.cons (r a) (x a)

theorem state_step (x : A → BitVec n) (r : A → Bool) :
    zeros (extend x r) = advance (zeros x) r := by
  funext a
  simp [zeros, extend, cons_eq_zero_iff, advance, Bool.and_comm]

abbrev Edge (A : Type*) := A × A × A

def flip (s r : A → Bool) (e : Edge A) : Bool :=
  let (a, b, c) := e
  if s b then r a && r b
  else if s a || s c then r a && !r b
  else r a || r b

def correction (s r : A → Bool) (e : Edge A) : Bool :=
  let (a, b, c) := e
  if s b then r a ^^ r b
  else if s a || s c then r b
  else false

theorem flip_eq (s r : A → Bool) (a b c : A) :
    flip s r (a,b,c) = ((r a || r b) ^^ correction s r (a,b,c)) := by
  simp only [flip, correction]
  cases s b <;> cases (s a || s c) <;> cases r a <;> cases r b <;> rfl

def phase (x : A → BitVec n) (e : Edge A) := negSign n (x e.1) (x e.2.1)

def consistent (x : A → BitVec n) (e : Edge A) : Prop :=
  x e.2.2 = x e.1 ^^^ x e.2.1

theorem phase_step (x : A → BitVec n) (r : A → Bool) (e : Edge A)
    (he : consistent x e) :
    phase (extend x r) e = (phase x e ^^ flip (zeros x) r e) := by
  obtain ⟨a,b,c⟩ := e
  change x c = x a ^^^ x b at he
  simp only [phase, extend, negSign_cons, flip, zeros, he, BitVec.xor_eq_zero_iff]
  by_cases hb : x b = 0#n
  · simp [hb]
  by_cases ha : x a = 0#n
  · simp [ha, hb]
  by_cases hab : x a = x b
  · simp [hab, hb]
  simp only [ha, hb, hab, ne_eq, not_false_eq_true, and_self, decide_true, decide_false,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases r a <;> cases r b <;> simp

def parity (f : Edge A → Bool) : List (Edge A) → Bool
  | [] => false
  | e :: w => f e ^^ parity f w

theorem row_step (x : A → BitVec n) (r : A → Bool) (w : List (Edge A))
    (hw : ∀ e ∈ w, consistent x e) :
    parity (phase (extend x r)) w =
      (parity (phase x) w ^^ parity (flip (zeros x) r) w) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [parity, phase_step x r e (hw e (by simp)), ih (fun f h => hw f (by simp [h])),
      parity, parity]
    cases phase x e <;> cases flip (zeros x) r e <;> cases parity (phase x) w <;>
      cases parity (flip (zeros x) r) w <;> rfl

def replay (w : List (Edge A)) (s : A → Bool) : List (A → Bool) → Bool
  | [] => false
  | r :: rows => parity (flip s r) w ^^ replay w (advance s r) rows

def lifted (w : List (Edge A)) {n : ℕ} (x : A → BitVec n) : List (A → Bool) → Bool
  | [] => parity (phase x) w
  | r :: rows => lifted w (extend x r) rows

theorem replay_eq (w : List (Edge A)) (x : A → BitVec n) (rows : List (A → Bool))
    (hx : ∀ e ∈ w, consistent x e)
    (hr : ∀ r ∈ rows, ∀ e ∈ w, r e.2.2 = (r e.1 ^^ r e.2.1)) :
    lifted w x rows = (parity (phase x) w ^^ replay w (zeros x) rows) := by
  induction rows generalizing n with
  | nil => simp [lifted, replay]
  | cons r rows ih =>
    have h (e : Edge A) (he : e ∈ w) : consistent (extend x r) e := by
      unfold consistent extend
      rw [hr r (by simp) e he, hx e he, BitVec.cons_xor_cons]
    rw [lifted, ih _ h (fun a ha => hr a (by simp [ha])), row_step x r w hx,
      state_step, replay, Bool.xor_assoc]

end Projection

end CayleyDickson.Tower
