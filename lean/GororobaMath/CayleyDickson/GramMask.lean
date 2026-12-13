/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramRowMean

/-!
# Binary certificates for signed walks

Bit i of a state records survival of form i. A row mask keeps exactly the
forms on which the row vanishes. Each entry supplies an integer numerator
and a potential. The checker proves contraction directly on that potential.
-/

@[expose] public section

open Filter Topology GramLimit

namespace CayleyDickson.Tower.Projection.Mask

inductive Tree where
  | empty
  | node (left : Tree) (key : ℕ) (value : ℤ) (weight : ℕ) (right : Tree)

def Tree.find (s : ℕ) : Tree → Option (ℤ × ℕ)
  | .empty => none
  | .node l k v p r =>
    if s < k then l.find s else if s = k then some (v, p) else r.find s

def Tree.all (f : ℕ → Bool) : Tree → Bool
  | .empty => true
  | .node l k _ _ r => f k && l.all f && r.all f

theorem Tree.checked (t : Tree) (f : ℕ → Bool) (h : t.all f = true)
    (s : ℕ) (hs : (t.find s).isSome = true) : f s = true := by
  induction t with
  | empty => simp [find] at hs
  | node l k v p r il ir =>
    simp only [all, Bool.and_eq_true] at h
    rw [find] at hs
    split at hs
    · exact il h.1.2 hs
    · split at hs
      · subst s
        exact h.1.1
      · exact ir h.2 hs

def Tree.ordered (lo hi : ℕ) : Tree → Bool
  | .empty => true
  | .node l k _ _ r =>
    decide (lo ≤ k ∧ k < hi) && l.ordered lo k && r.ordered (k + 1) hi

def Tree.data (t : Tree) (s : ℕ) := (t.find s).getD (0, 0)

variable {m : ℕ} {R : Type} [Fintype R]

def bits (s : ℕ) (a : BitVec m) := s.testBit a.toNat

def row (keep : R → ℕ) (r : R) (a : BitVec m) := !bits (keep r) a

def sign (w : List (Edge (BitVec m))) (keep : R → ℕ) (s : ℕ) (r : R) : ℤ :=
  if parity (flip (bits s) (row keep r)) w then -1 else 1

def valid (w : List (Edge (BitVec m))) (keep : R → ℕ) (t : Tree) (d : ℤ)
    (s : ℕ) : Bool := decide (0 < d ∧
  (∀ r, (t.find (s &&& keep r)).isSome = true) ∧
  2 * (∑ r, (t.data (s &&& keep r)).2) ≤ Fintype.card R * (t.data s).2 ∧
  (∑ r, sign w keep s r * (t.data (s &&& keep r)).1) = (t.data s).1 * Fintype.card R ∧
  |d - (t.data s).1| ≤ 2 * ((t.data s).2 : ℤ) * d)

omit [Fintype R] in
theorem advance_bits (keep : R → ℕ) (s : ℕ) (r : R) :
    advance (bits s) (row keep r) = (bits (s &&& keep r) : BitVec m → Bool) := by
  funext a
  simp [bits, advance, row, Nat.testBit_and]

variable [Nonempty R]

theorem limit (w : List (Edge (BitVec m))) (keep : R → ℕ) (t : Tree) (d : ℤ)
    (pos : 0 < d) (ok : t.all (valid w keep t d) = true)
    (s : ℕ) (hs : (t.find s).isSome = true) :
    Tendsto (rowMean (row keep) (fun rs => polarity (replay w (bits s) rs)))
      atTop (𝓝 (((t.data s).1 : ℝ) / d)) := by
  have checks (u : ℕ) (hu : (t.find u).isSome = true) :=
    (of_decide_eq_true (t.checked _ ok u hu : valid w keep t d u = true)).2
  let T : Transfer {u // (t.find u).isSome = true} R := {
    child := fun x r => ⟨x.val &&& keep r, (checks _ x.property).1 r⟩
    sign := fun x r => sign w keep x.val r
    weight := fun x => (t.data x.val).2
    bound := by
      intro x r
      unfold sign
      split <;> norm_num
    halve := by
      intro x
      exact_mod_cast (checks _ x.property).2.1 }
  let g := fun x : {u // (t.find u).isSome = true} => ((t.data x.val).1 : ℝ) / d
  have hd : 0 < (d : ℝ) := by exact_mod_cast pos
  have fixed : T.step g = g := by
    funext x
    change (∑ r, (sign w keep x.val r : ℝ) *
      (((t.data (x.val &&& keep r)).1 : ℝ) / d)) / Fintype.card R =
      ((t.data x.val).1 : ℝ) / d
    have hr : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [div_eq_iff hr, div_mul_eq_mul_div]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    exact_mod_cast (checks _ x.property).2.2.1
  have init (x : {u // (t.find u).isSome = true}) : |1 - g x| ≤ 2 * T.weight x := by
    change |1 - ((t.data x.val).1 : ℝ) / d| ≤ 2 * ((t.data x.val).2 : ℝ)
    rw [one_sub_div hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact_mod_cast (checks _ x.property).2.2.2
  have agree (n : ℕ) (x : {u // (t.find u).isSome = true}) (c : ℝ) :
      rowMean (row keep) (fun rs => c * polarity (replay w (bits x.val) rs)) n =
        c * (T.step^[n] (fun _ => 1)) x := by
    induction n generalizing x c with
    | zero => simp [rowMean, replay, polarity]
    | succ n ih =>
      rw [rowMean, Function.iterate_succ_apply', Transfer.step, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      simp only [replay, polarity_xor, ← mul_assoc, advance_bits]
      rw [ih ⟨_, (checks _ x.property).1 r⟩]
      simp [T, sign, polarity, apply_ite Int.cast]
  have eqn := fun n => agree n ⟨s, hs⟩ 1
  simp only [one_mul] at eqn
  exact (tendsto_congr' (Filter.Eventually.of_forall eqn)).mpr
    (T.converges (fun _ => 1) g fixed init ⟨s, hs⟩)

end CayleyDickson.Tower.Projection.Mask
