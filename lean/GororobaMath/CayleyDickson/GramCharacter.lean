/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramRowMean

/-!
# Convergence of paired walks and cancellation of terminal signs

The polarization of the terminal sign telescopes along the walk.
Each label contributes twice. A nontrivial character therefore gives
zero after averaging one row at the empty state. The expected number
of surviving forms halves at each step and bounds the remaining error.
-/

@[expose] public section

open Filter Topology GramLimit
namespace GramLimit.Transfer
variable {S R : Type*} [Fintype R] [Nonempty R] (t : Transfer S R)

theorem exists_limit (f : S → ℝ)
    (h : ∀ s, |f s - t.step f s| ≤ 2 * t.weight s) (s : S) :
    ∃ x, Tendsto (fun n => (t.step^[n] f) s) atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric (1/2) (2 * t.weight s) (by norm_num)
  have err (n : ℕ) (u : S) :
      |(t.step^[n] f) u - (t.step^[n] (t.step f)) u| ≤
        2 * (1 / 2 : ℝ) ^ n * t.weight u := by
    induction n generalizing u with
    | zero => simpa using h u
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, ← mul_assoc]
      exact t.step_bound _ _ _ (by positivity) ih u
  intro n
  rw [Real.dist_eq, Function.iterate_succ_apply, mul_right_comm]
  exact err n s

theorem unit_bound (f : S → ℝ) (hf : ∀ s, |f s| ≤ 1) (s : S) :
    |t.step f s| ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [step, abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _r : R, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (t.bound s r)).trans (hf _)
    _ = _ := by simp

theorem after_one (f : S → ℝ) (hf : ∀ s, |f s| ≤ 1)
    (h : ∀ s, (t.weight s = 0 ∧ t.step f s = t.step (t.step f) s) ∨ 1 ≤ t.weight s) (s : S) :
    ∃ x, Tendsto (fun n => (t.step^[n] f) s) atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := t.exists_limit (t.step f) (by
    intro u
    rcases h u with ⟨hz, he⟩ | he
    · rw [← he, sub_self, abs_zero, hz, mul_zero]
    · apply (abs_sub _ _).trans
      linarith [t.unit_bound f hf u, t.unit_bound _ (t.unit_bound f hf) u]) s
  refine ⟨x, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simpa only [Function.iterate_succ_apply] using hx

end GramLimit.Transfer

namespace CayleyDickson.Tower.Projection
variable {A R : Type*} [DecidableEq A] [Fintype R] [Nonempty R]

theorem row_limit (w : List (Edge A)) (row : R → A → Bool)
    (s : Finset A) (half : ∀ a ∈ s, ∃ e : Equiv.Perm R, ∀ i, row (e i) a = !row i a)
    (term : (∑ i, factor w row ∅ i) = 0 ∨ (∑ i, factor w row ∅ i) = Fintype.card R) :
    ∃ x, Tendsto (fun n => ((averageStep w row)^[n] (fun _ => 1)) s) atTop (𝓝 x) ∧
      ((∑ i, factor w row ∅ i) = 0 → x = 0) := by
  let t : Transfer {u // u ⊆ s} R := {
    child := fun u r => ⟨nextState row u.val r, (Finset.filter_subset _ _).trans u.property⟩
    sign := fun u r => factor w row u.val r
    weight := fun u => u.val.card
    bound := by
      intro u r
      unfold factor
      split <;> norm_num
    halve := by
      intro u
      have eq (r : R) : ((nextState row u.val r).card : ℝ) =
          ∑ a ∈ u.val, if !row r a then (1 : ℝ) else 0 := by simp [nextState]
      simp only [eq]
      rw [Finset.sum_comm, Finset.mul_sum]
      have aux (a : A) (ha : a ∈ u.val) :
          2 * (∑ i, if !row i a then (1 : ℝ) else 0) = Fintype.card R := by
        obtain ⟨e, he⟩ := half a (u.property ha)
        exact Transfer.half_rows (fun i => !row i a) e (fun i => by simp [he])
      rw [Finset.sum_congr rfl aux]
      simp [mul_comm] }
  let z : {u // u ⊆ s} := ⟨∅, Finset.empty_subset s⟩
  let f := fun _ : {u // u ⊆ s} => (1 : ℝ)
  have at_zero (g : {u // u ⊆ s} → ℝ) :
      t.step g z = (↑(∑ i, factor w row ∅ i) : ℝ) * g z / Fintype.card R := by
    have hz (r : R) : t.child z r = z := by
      apply Subtype.ext
      simp [t, z, nextState]
    simp only [Transfer.step, hz, ← Finset.sum_mul, Int.cast_sum]
    rfl
  have agree (n : ℕ) (u : {u // u ⊆ s}) :
      (t.step^[n] f) u = ((averageStep w row)^[n] (fun _ => 1)) u.val := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Transfer.step, averageStep]
      simp only [ih]
      rfl
  have one (u) : |f u| ≤ 1 := by simp [f]
  let root : {u // u ⊆ s} := ⟨s, Finset.Subset.refl s⟩
  have large (u : {u // u ⊆ s}) (h : u ≠ z) : 1 ≤ t.weight u := by
    have hu : u.val ≠ ∅ := fun he => h (Subtype.ext he)
    change (1 : ℝ) ≤ u.val.card
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hu)
  by_cases zero : (∑ i, factor w row ∅ i) = 0
  · refine ⟨0, (tendsto_add_atTop_iff_nat 1).mp ?_, fun _ => rfl⟩
    have ht := t.converges (t.step f) (fun _ => 0) (by ext; simp [Transfer.step]) (by
      intro u
      by_cases h : u = z
      · subst u
        simp [at_zero, zero, t, z]
      · rw [sub_zero]
        linarith [large u h, t.unit_bound f one u]) root
    simp only [← Function.iterate_succ_apply, agree] at ht
    exact ht
  · have ht := t.after_one f one (by
      intro u
      by_cases h : u = z
      · subst u
        left
        refine ⟨by simp [t, z], ?_⟩
        have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        simp [at_zero, term.resolve_left zero, hc, f]
      · exact .inr (large u h)) root
    obtain ⟨x, hx⟩ := ht
    simp only [agree] at hx
    exact ⟨x, hx, fun h => (zero h).elim⟩

end CayleyDickson.Tower.Projection

namespace CayleyDickson.Tower.Projection
variable {m : ℕ}
def bitsum (f : BitVec m → Bool) : List (BitVec m) → Bool
  | [] => false
  | p :: w => f p ^^ bitsum f w

theorem bitsum_perm (f : BitVec m → Bool) {w v : List (BitVec m)} (h : w.Perm v) :
    bitsum f w = bitsum f v := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [bitsum, ih]
  | swap => simp [bitsum, Bool.xor_left_comm]
  | trans _ _ a b => exact a.trans b

theorem bitsum_double (f : BitVec m → Bool) (w : List (BitVec m)) :
    bitsum f (w ++ w) = false := by
  have aux (v : List (BitVec m)) : bitsum f (v ++ w) = (bitsum f v ^^ bitsum f w) := by
    induction v with
    | nil => simp [bitsum]
    | cons _ _ ih => simp [bitsum, ih]
  simp [aux]

def terminal (r : BitVec m → Bool) (t : Bool) (j : BitVec m) (w : List (BitVec m)) :=
  parity (flip (fun _ => false) r) (edges t j w)

theorem polarization (r q : BitVec m → Bool)
    (hr : ∀ a b, r (a ^^^ b) = (r a ^^ r b))
    (hq : ∀ a b, q (a ^^^ b) = (q a ^^ q b))
    (t : Bool) (j : BitVec m) (w : List (BitVec m)) :
    (terminal (fun a => r a ^^ q a) t j w ^^ terminal r t j w ^^ terminal q t j w) =
      ((r j && q j) ^^ (r (finish j w) && q (finish j w)) ^^
        bitsum (fun a => r a && q a) w) := by
  induction w generalizing j t with
  | nil => simp [terminal, parity, edges, finish, bitsum]
  | cons p w ih =>
    have step (f : BitVec m → Bool) (hf : ∀ a b, f (a ^^^ b) = (f a ^^ f b)) :
        terminal f t j (p :: w) = ((f p || f j) ^^ terminal f (!t) (p ^^^ j) w) := by
      have h : (f p || f (if t then p ^^^ j else j)) = (f p || f j) := by
        cases t
        · rfl
        · rw [ite_eq_left rfl, hf]
          cases f p <;> cases f j <;> rfl
      exact congrArg (fun b => b ^^ terminal f (!t) (p ^^^ j) w) h
    have hs (a b : BitVec m) :
        (r (a ^^^ b) ^^ q (a ^^^ b)) = ((r a ^^ q a) ^^ (r b ^^ q b)) := by
      rw [hr, hq]
      simp [Bool.xor_left_comm, Bool.xor_comm]
    rw [step _ hs, step _ hr, step _ hq]
    have aux (a b c d e f : Bool) :
        ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f)) = ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) := by
      simp [Bool.xor_left_comm, Bool.xor_comm]
    rw [aux, ih, finish, bitsum, hr, hq]
    generalize (r (finish (p ^^^ j) w) && q (finish (p ^^^ j) w)) = u
    generalize bitsum (fun a => r a && q a) w = v
    cases r p <;> cases q p <;> cases r j <;> cases q j <;> cases u <;> cases v <;> rfl

variable {R : Type*} [Fintype R]

theorem character (row : R → BitVec m → Bool)
    (hr : ∀ i a b, row i (a ^^^ b) = (row i a ^^ row i b))
    (shift : ∀ i, ∃ e : Equiv.Perm R, ∀ k a, row (e k) a = (row i a ^^ row k a))
    (j : BitVec m) (w v : List (BitVec m)) (hw : w.Perm (v ++ v)) (hc : j = finish j w)
    (t : Bool) (i : R) (hi : terminal (row i) t j w = true) :
    (∑ k, factor (edges t j w) row ∅ k) = 0 := by
  obtain ⟨e, he⟩ := shift i
  have neg (k : R) : factor (edges t j w) row ∅ (e k) = -factor (edges t j w) row ∅ k := by
    have h := polarization _ _ (hr i) (hr k) t j w
    rw [bitsum_perm _ hw, bitsum_double, ← hc, hi, ← funext (he k)] at h
    simp only [factor, Finset.notMem_empty, decide_false]
    unfold terminal at h
    revert h
    cases parity (flip (fun _ => false) (row (e k))) (edges t j w) <;>
      cases parity (flip (fun _ => false) (row k)) (edges t j w) <;> simp
  have h := Equiv.sum_comp e (factor (edges t j w) row ∅)
  simp only [neg, Finset.sum_neg_distrib] at h
  omega

end CayleyDickson.Tower.Projection

namespace CayleyDickson.Tower.Projection
variable {m : ℕ} {R : Type*} [Fintype R] [Nonempty R]

theorem paired_limit (row : R → BitVec m → Bool)
    (hr : ∀ i a b, row i (a ^^^ b) = (row i a ^^ row i b))
    (shift : ∀ i, ∃ e : Equiv.Perm R, ∀ k a, row (e k) a = (row i a ^^ row k a))
    (j : BitVec m) (w v : List (BitVec m)) (hw : w.Perm (v ++ v)) (hc : j = finish j w)
    (t : Bool)
    (sep : ∀ a ∈ (edges t j w).flatMap (fun (a, b, c) => [a, b, c]), ∃ i, row i a = true) :
    ∃ x, Tendsto (rowMean row (grow t j w (fun _ => 0#0))) atTop (𝓝 x) ∧
      ((∃ i, terminal (row i) t j w = true) → x = 0) := by
  let s := ((edges t j w).flatMap fun (a, b, c) => [a, b, c]).toFinset
  have half : ∀ a ∈ s, ∃ e : Equiv.Perm R, ∀ i, row (e i) a = !row i a := by
    intro a ha
    obtain ⟨i, hi⟩ := sep a (List.mem_toFinset.mp ha)
    obtain ⟨e, he⟩ := shift i
    exact ⟨e, fun k => by simp [he, hi]⟩
  have zero : (∃ i, terminal (row i) t j w = true) →
      (∑ k, factor (edges t j w) row ∅ k) = 0 := by
    rintro ⟨i, hi⟩
    exact character row hr shift j w v hw hc t i hi
  obtain ⟨x, hx, hz⟩ := row_limit (edges t j w) row s half (by
    by_cases h : ∃ i, terminal (row i) t j w = true
    · exact .inl (zero h)
    right
    have aux (i : R) : factor (edges t j w) row ∅ i = 1 := by
      have hi : terminal (row i) t j w ≠ true := fun he => h ⟨i, he⟩
      unfold terminal at hi
      simp [factor, hi]
    simp [aux])
  exact ⟨x, hx.congr (fun n => (mean_walk t j w hc row hr n).symm), hz ∘ zero⟩

end CayleyDickson.Tower.Projection
