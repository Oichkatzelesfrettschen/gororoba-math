/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramEdge
public import GororobaMath.CayleyDickson.GramTransfer

/-!
# Closed signed transition certificates

Use a common positive integer denominator. Check every successor before
collecting equal states, including children with zero total coefficient.
The state table may omit unreachable states. The caller proves membership
of the initial state and supplies the row space and edge list.
-/

@[expose] public section

open Filter Topology GramLimit

namespace CayleyDickson.Tower.Projection

variable {A R : Type*} [DecidableEq A] [Fintype R]

def nextState (row : R → A → Bool) (s : Finset A) (r : R) :=
  s.filter fun a => !row r a

def factor (w : List (Edge A)) (row : R → A → Bool) (s : Finset A) (r : R) : ℤ :=
  if parity (flip (fun a => decide (a ∈ s)) (row r)) w then -1 else 1

structure Table (A : Type*) where
  states : Finset (Finset A)
  scale : ℤ
  value : Finset A → ℤ

variable (w : List (Edge A)) (row : R → A → Bool) (c : Table A)

def accepts : Bool := decide (0 < c.scale ∧ ∀ s ∈ c.states,
  (∀ r, nextState row s r ∈ c.states) ∧
  2 * (∑ r, (nextState row s r).card) ≤ Fintype.card R * s.card ∧
  (∑ r, factor w row s r * c.value (nextState row s r)) = c.value s * Fintype.card R ∧
  |c.scale - c.value s| ≤ 2 * (s.card : ℤ) * c.scale)

noncomputable def averageStep (f : Finset A → ℝ) (s : Finset A) : ℝ :=
  (∑ r, (factor w row s r : ℝ) * f (nextState row s r)) / Fintype.card R

omit [Fintype R] in
theorem next_bits (s : Finset A) (r : R) :
    (fun a => decide (a ∈ nextState row s r)) =
      advance (fun a => decide (a ∈ s)) (row r) := by
  funext a
  simp [nextState, advance]

variable [Nonempty R]

theorem certificate_limit (ok : accepts w row c = true) (s : Finset A) (hs : s ∈ c.states) :
    Tendsto (fun n : ℕ => ((averageStep w row)^[n] (fun _ => 1)) s)
      atTop (𝓝 ((c.value s : ℝ) / c.scale)) := by
  unfold accepts at ok
  obtain ⟨pos, checks⟩ := of_decide_eq_true ok
  let t : Transfer {x // x ∈ c.states} R := {
    child := fun x r => ⟨nextState row x.val r, (checks _ x.property).1 r⟩
    sign := fun x r => factor w row x.val r
    weight := fun x => x.val.card
    bound := by
      intro x r
      unfold factor
      split <;> norm_num
    halve := by
      intro x
      exact_mod_cast (checks _ x.property).2.1 }
  let g := fun x : {x // x ∈ c.states} => (c.value x.val : ℝ) / c.scale
  have hc : 0 < (c.scale : ℝ) := by exact_mod_cast pos
  have fixed : t.step g = g := by
    funext x
    change (∑ r, (factor w row x.val r : ℝ) *
      ((c.value (nextState row x.val r) : ℝ) / c.scale)) / Fintype.card R =
      (c.value x.val : ℝ) / c.scale
    have hr : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [div_eq_iff hr, div_mul_eq_mul_div]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    exact_mod_cast (checks _ x.property).2.2.1
  have init (x : {x // x ∈ c.states}) : |1 - g x| ≤ 2 * t.weight x := by
    change |1 - (c.value x.val : ℝ) / c.scale| ≤ 2 * (x.val.card : ℝ)
    rw [one_sub_div hc.ne', abs_div, abs_of_pos hc, div_le_iff₀ hc]
    exact_mod_cast (checks _ x.property).2.2.2
  have agree (n : ℕ) (x : {x // x ∈ c.states}) :
      (t.step^[n] (fun _ => 1)) x = ((averageStep w row)^[n] (fun _ => 1)) x.val := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Transfer.step, averageStep]
      simp only [ih]
      rfl
  have h := t.converges (fun _ => 1) g fixed init ⟨s,hs⟩
  simp only [agree] at h
  exact h

end CayleyDickson.Tower.Projection
