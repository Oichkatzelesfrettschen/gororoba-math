/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramTriangle

/-!
# Uniform row averages of signed walks

Each new bit selects one row uniformly. The projected state tracks
only the edge forms. Two states that agree on these forms give the same
sign, even though the initial assignment vanishes on every form.
-/

@[expose] public section

open Filter Topology

namespace CayleyDickson.Tower.Projection

variable {A R : Type*} [DecidableEq A] [Fintype R]

omit [DecidableEq A] in
theorem congr_flip (w : List (Edge A)) (s t r : A → Bool)
    (h : ∀ a ∈ w.flatMap (fun (a, b, c) => [a, b, c]), s a = t a) :
    parity (flip s r) w = parity (flip t r) w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨a, b, c⟩ := e
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil] at h
    rw [parity, parity, ih (fun x hx => h x (.inr hx))]
    simp only [flip, h a (by simp), h b (by simp), h c (by simp)]

noncomputable def rowMean (row : R → A → Bool) (f : List (A → Bool) → ℝ) : ℕ → ℝ
  | 0 => f []
  | n + 1 => (∑ r, rowMean row (fun rs => f (row r :: rs)) n) / Fintype.card R

theorem mean_replay (w : List (Edge A)) (row : R → A → Bool) (n : ℕ)
    (s : Finset A) (t : A → Bool) (c : ℝ)
    (h : ∀ a ∈ w.flatMap (fun (a, b, c) => [a, b, c]), t a = decide (a ∈ s)) :
    rowMean row (fun rs => c * polarity (replay w t rs)) n =
      c * ((averageStep w row)^[n] (fun _ => 1)) s := by
  induction n generalizing s t c with
  | zero => simp [rowMean, replay, polarity]
  | succ n ih =>
    rw [rowMean, Function.iterate_succ_apply', averageStep, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp only [replay, polarity_xor, ← mul_assoc]
    rw [ih (nextState row s r) (advance t (row r)) _ (by
      intro a ha
      simp [advance, h a ha, nextState])]
    rw [congr_flip w t _ (row r) h]
    simp [factor, polarity, apply_ite Int.cast]

omit [DecidableEq A] in
theorem rowMean_congr (row : R → A → Bool) (n : ℕ) (f g : List (A → Bool) → ℝ)
    (h : ∀ rs, (∀ r ∈ rs, ∃ i, row i = r) → f rs = g rs) :
    rowMean row f n = rowMean row g n := by
  induction n generalizing f g with
  | zero => exact h [] (by simp)
  | succ n ih =>
    rw [rowMean, rowMean]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply ih
    intro rs hrs
    apply h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨i, rfl⟩
    · exact hrs _ hr

theorem mean_walk {m : ℕ} (t : Bool) (j : BitVec m) (w : List (BitVec m))
    (hc : j = finish j w) (row : R → BitVec m → Bool)
    (hr : ∀ i a b, row i (a ^^^ b) = (row i a ^^ row i b)) (n : ℕ) :
    rowMean row (grow t j w (fun _ => 0#0)) n =
      ((averageStep (edges t j w) row)^[n] (fun _ => 1))
        ((edges t j w).flatMap fun (a, b, c) => [a, b, c]).toFinset := by
  rw [← one_mul (((averageStep _ _)^[n] _) _), ← mean_replay _ _ _ _ (fun _ => true) _ (by
    intro a ha
    simp [ha])]
  apply rowMean_congr
  intro rs hrs
  rw [one_mul]
  apply walk_replay _ _ _ hc
  intro r h
  obtain ⟨i, rfl⟩ := hrs r h
  exact hr i

theorem triangle_walk_limit :
    Tendsto (rowMean triangleRow (grow false 1#4 [2, 4, 8, 2, 4, 8] (fun _ => 0#0)))
      atTop (𝓝 0) := by
  have hr : ∀ i a b, triangleRow i (a ^^^ b) = (triangleRow i a ^^ triangleRow i b) := by
    intro i a b
    simp only [triangleRow, BitVec.getElem_xor]
    generalize i.val.testBit 0 = x
    generalize i.val.testBit 1 = y
    generalize i.val.testBit 2 = z
    generalize i.val.testBit 3 = u
    cases x <;> cases y <;> cases z <;> cases u <;> simp [Bool.xor_left_comm, Bool.xor_comm]
  exact triangle_limit.congr (fun n =>
    (mean_walk false 1#4 [2, 4, 8, 2, 4, 8] (by decide) triangleRow hr n).symm)

end CayleyDickson.Tower.Projection
