/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFactorial
public import GororobaMath.CayleyDickson.GramLimitValue

/-!
# Rational evaluation of the limiting Gram moments

Each insertion code gives a closed doubled word on k+1 binary coordinates.
Its normalized signed walk is the row-average iterate started at the set
of its edge forms, so its limit is `limitValue` of that set. Summing over
the codes gives `moments k` as an explicit rational number for every k.
-/

@[expose] public section

open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.AllOrders.Pairing

/-- Edges of the walk whose labels follow the code `t` on coordinates
1 through k; coordinate zero holds the starting vertex. -/
def codePath (k : ℕ) (t : List ℕ) : List (Edge (BitVec (k + 1))) :=
  edges false (axis (0 : Fin (k + 1)))
    (((nest (List.finRange k) t).map Fin.succ).map axis)

def codeForms (k : ℕ) (t : List ℕ) : Finset (BitVec (k + 1)) :=
  ((codePath k t).flatMap fun (a, b, c) => [a, b, c]).toFinset

def codeLimit (k : ℕ) (t : List ℕ) : ℚ :=
  limitValue (codePath k t) (readRow (m := k + 1)) (codeForms k t)

/-- Sum over insertion codes: the first slot ranges over 2k+1 positions. -/
def codeSum : (k : ℕ) → (List ℕ → ℚ) → ℚ
  | 0, g => g []
  | k + 1, g => ∑ i : Fin (2 * k + 1), codeSum k fun t => g (i.val :: t)

/-- The limiting moment of order k as a rational number. -/
def momentValue (k : ℕ) : ℚ := codeSum k (codeLimit k)

theorem codeSum_eq (k : ℕ) (g : List ℕ → ℚ) :
    (codeSum k g : ℝ) = ∑ t : Code k, (g t.val : ℝ) := by
  induction k generalizing g with
  | zero =>
    rw [codeSum, Fintype.sum_unique]
    rfl
  | succ k ih =>
    rw [codeSum, Rat.cast_sum, ← (slotEquiv k).sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => ih _

theorem zero_row (k : ℕ) : ∃ r : Row (k + 1), ∀ a, readRow r a = false := by
  refine ⟨fun _ => false, fun a => ?_⟩
  unfold readRow
  induction List.finRange (k + 1) with
  | nil => rfl
  | cons i l ih => simp only [scan, Bool.and_false, ih, Bool.xor_false]

theorem value_eq {k : ℕ} (t : Code k) : value t = codeLimit k t.val := by
  have hw := doubled_word t
  let w := word t
  let v := ((List.finRange k).map Fin.succ).map axis
  let z := w.map Fin.succ
  let b := axis (0 : Fin (k + 1))
  have h : (z.map axis).Perm (v ++ v) := by
    simpa only [doubled, List.map_append] using (hw.map Fin.succ).map axis
  have hc : b = finish b (z.map axis) := by
    rw [finish_perm _ _ h, finish_append, ← finish_perm _ _ (List.reverse_perm v)
      (finish b v), finish_reverse]
  have lim := limitValue_tendsto (codePath k t.val) (readRow (m := k + 1)) (zero_row k)
    (codeForms k t.val)
  refine tendsto_nhds_unique (converges t) (lim.congr fun n => ?_)
  change ((averageStep (edges false b (z.map axis)) readRow)^[n] (fun _ => 1))
    ((edges false b (z.map axis)).flatMap fun (a, b, c) => [a, b, c]).toFinset = term t n
  rw [← mean_walk false b (z.map axis) hc readRow (fun i => linear i) n]
  unfold term
  change _ = (∑ x : Fin k → BitVec n, ∑ j, signedWalk false j j (w.map x)) / _
  have hr := assignment_walk readRow axis (Equiv.refl (Row (k + 1))) read_axis false 0 z n
  rw [hr, cons_sum, Finset.sum_comm]
  simp only [z, List.map_map, Fin.cons_zero,
    show ∀ (p : BitVec n) (x : Fin k → BitVec n),
      (Fin.cons p x : Fin (k + 1) → BitVec n) ∘ Fin.succ = x from
        fun p x => by funext j; simp]
  simp [Row]

/-- Every limiting sphere moment equals the rational recurrence value. -/
theorem moments_eq (k : ℕ) : moments k = momentValue k := by
  rw [sum_values, momentValue, codeSum_eq]
  exact Finset.sum_congr rfl fun t _ => value_eq t

open scoped Classical in
/-- Codes whose terminal character is nontrivial have limit zero, so the
sum runs over the k! surviving pairings alone. -/
theorem moments_survivors (k : ℕ) :
    moments k = ∑ t ∈ Finset.univ.filter (fun t : Code k => survives (word t)),
      (codeLimit k t.val : ℝ) := by
  rw [sum_values, ← Finset.sum_subset (Finset.filter_subset _ Finset.univ)
    fun t _ h => vanishes t (by simpa using h)]
  exact Finset.sum_congr rfl fun t _ => value_eq t

/-- Kernel evaluation at orders zero through two: one, one and three codes on
2, 4 and 8 rows; the whole module builds in 7.5 s (single run, Lean 4.35.0). -/
theorem momentValue_small :
    momentValue 0 = 1 ∧ momentValue 1 = 1 ∧ momentValue 2 = 2 := by
  decide +kernel

theorem moments_small : moments 0 = 1 ∧ moments 1 = 1 ∧ moments 2 = 2 := by
  obtain ⟨h0, h1, h2⟩ := momentValue_small
  refine ⟨?_, ?_, ?_⟩ <;> rw [moments_eq] <;>
    simp only [h0, h1, h2, Rat.cast_one, Rat.cast_ofNat]

end CayleyDickson.Tower.Projection.AllOrders.Pairing
