/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramRank
public import GororobaMath.CayleyDickson.GramCertificate
public import Mathlib.Tactic.Linarith

/-!
# Cancellation at a surviving set of forms

A translation invisible on the surviving forms preserves the next state.
If its sign is negative, every continuation cancels at the first step.
-/

@[expose] public section

namespace CayleyDickson.Tower.Projection

variable {A V : Type*} [DecidableEq A] [Fintype V]
  (w : List (Edge A)) (row : V → A → Bool)
  (x : V) (e : Equiv.Perm V) (shift : ∀ y a, row (e y) a = (row x a ^^ row y a))
  (terminal : ∀ x, parity (flip (fun _ => false) (row x)) w = false)
  (s : Finset A) (fixes : ∀ a ∈ s, row x a = false)
  (negative : factor w row s x = -1)

include shift fixes in
omit [Fintype V] in
theorem translate_child (y : V) : nextState row s (e y) = nextState row s y := by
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
