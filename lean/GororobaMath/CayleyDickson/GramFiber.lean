/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramRank
public import GororobaMath.CayleyDickson.GramCharacter
public import Mathlib.Tactic.Linarith

/-!
# Cancellation at a surviving set of forms

A translation invisible on the surviving forms preserves the next state.
If its sign is negative, every continuation cancels at the first step.
-/

@[expose] public section

namespace CayleyDickson.Tower.Projection
section Chord

variable {m : ℕ} (r : BitVec m → Bool)
  (linear : ∀ a b, r (a ^^^ b) = (r a ^^ r b))

include linear

theorem terminal_cons (t : Bool) (j a : BitVec m) (w : List (BitVec m)) :
    terminal r t j (a :: w) = ((r a || r j) ^^ terminal r (!t) (a ^^^ j) w) := by
  have h : (r a || r (if t then a ^^^ j else j)) = (r a || r j) := by
    cases t
    · rfl
    · rw [ite_eq_left rfl, linear]
      cases r a <;> cases r j <;> rfl
  exact congrArg (fun b => b ^^ terminal r (!t) (a ^^^ j) w) h

theorem terminal_skip (u w : List (BitVec m)) (hu : ∀ a ∈ u, r a = false)
    (t : Bool) (j : BitVec m) :
    ∃ t' j', r j' = r j ∧ terminal r t j (u ++ w) =
      ((u.length % 2 == 1 && r j) ^^ terminal r t' j' w) := by
  induction u generalizing t j with
  | nil => exact ⟨t, j, rfl, by simp⟩
  | cons a u ih =>
    have ha := hu a (by simp)
    obtain ⟨t',j',hj,he⟩ := ih (fun b hb => hu b (by simp [hb])) (!t) (a ^^^ j)
    rw [linear, ha, Bool.false_xor] at hj he
    refine ⟨t', j', hj, ?_⟩
    rw [List.cons_append, terminal_cons r linear, ha, he, List.length_cons]
    have alt : ((u.length + 1) % 2 == 1) = !(u.length % 2 == 1) := by
      rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
      omega
    rw [alt]
    cases r j <;> cases (u.length % 2 == 1) <;> simp

/-- The two selected endpoints contribute two flips. The intervening
edges each contribute one more, so odd separation in the interior cancels. -/
theorem terminal_chord (u v w : List (BitVec m)) (a j : BitVec m) (t : Bool)
    (ha : r a = true) (hj : r j = false) (hu : ∀ b ∈ u, r b = false)
    (hv : ∀ b ∈ v, r b = false) (hw : ∀ b ∈ w, r b = false) :
    terminal r t j (u ++ a :: (v ++ a :: w)) = (v.length % 2 == 1) := by
  obtain ⟨t₁,j₁,h₁,e₁⟩ := terminal_skip r linear u (a :: (v ++ a :: w)) hu t j
  obtain ⟨t₂,j₂,h₂,e₂⟩ := terminal_skip r linear v (a :: w) hv (!t₁) (a ^^^ j₁)
  obtain ⟨t₃,j₃,_,e₃⟩ := terminal_skip r linear w [] hw (!t₂) (a ^^^ j₂)
  rw [List.append_nil] at e₃
  rw [e₁, terminal_cons r linear, e₂, terminal_cons r linear, e₃]
  rw [linear, h₁, hj, ha] at h₂
  simp [linear, h₁, h₂, ha, hj, terminal, edges, parity]

end Chord

variable {A V : Type*} [DecidableEq A] [Fintype V]
  (w : List (Edge A)) (row : V → A → Bool)
  (x : V) (e : Equiv.Perm V) (shift : ∀ y a, row (e y) a = (row x a ^^ row y a))
  (terminal : ∀ y, parity (flip (fun _ => false) (row y)) w = false)
  (s : Finset A) (fixes : ∀ a ∈ s, row x a = false)
  (negative : factor w row s x = -1)

include shift fixes in
omit [Fintype V] [DecidableEq A] in
theorem translate_child (y : V) : nextState row s (e y) = nextState row s y := by
  classical
  ext a
  by_cases ha : a ∈ s
  · simp [nextState, ha, shift, fixes a ha]
  · simp [nextState, ha]

include shift terminal fixes negative

theorem cancel_step (f : Finset A → ℝ) : averageStep w row f s = 0 := by
  let g := fun y => (factor w row s y : ℝ) * f (nextState row s y)
  have neg (y : V) : g (e y) = -g y := by
    have mul : factor w row s (e y) = factor w row s x * factor w row s y :=
      by
        unfold factor
        simp only [flip_decompose (fun a => decide (a ∈ s)), terminal, Bool.false_xor]
        rw [show row (e y) = fun a => row x a ^^ row y a from funext (shift y), correction_add]
        cases parity (correction (fun a => decide (a ∈ s)) (row x)) w <;>
          cases parity (correction (fun a => decide (a ∈ s)) (row y)) w <;> decide
    simp [g, translate_child row x e shift s fixes, mul, negative]
  have eq := Equiv.sum_comp e g
  change (∑ y, g (e y)) = ∑ y, g y at eq
  simp only [neg, Finset.sum_neg_distrib] at eq
  have zero : ∑ y, g y = 0 := by linarith
  exact (congrArg (fun z : ℝ => z / Fintype.card V) zero).trans (zero_div _)

theorem cancel_iterate (f : Finset A → ℝ) (n : ℕ) :
    ((averageStep w row)^[n + 1] f) s = 0 := by
  rw [Function.iterate_succ_apply']
  exact cancel_step w row x e shift terminal s fixes negative _

end CayleyDickson.Tower.Projection
