/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Finite support for paired comparisons

A draw contributes one sign after averaging its paired gains. Zero gains
consume the same budget as losses. For photometry, each weight belongs
to one common time bin. The bound uses neither independence nor a noise law.
-/

public section

namespace ConditionalSupport

/-- A positive mean over a nonempty family is equivalent to a positive sum. -/
theorem positive_mean {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    0 < (∑ i ∈ s, g i) / s.card ↔ 0 < ∑ i ∈ s, g i := by
  have h : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  rw [lt_div_iff₀ h, zero_mul]

/-- A prefix admits a passing completion exactly when its nonpositive
draws fit the total budget. The completion may use every remaining draw. -/
theorem completion_iff (total threshold seen wins : ℕ) (ht : threshold ≤ total)
    (hs : seen ≤ total) (hw : wins ≤ seen) :
    (∃ extra ≤ total - seen, threshold ≤ wins + extra) ↔ seen - wins ≤ total - threshold := by
  constructor
  · rintro ⟨extra, h, h'⟩
    omega
  · intro h
    exact ⟨total - seen, le_rfl, by omega⟩

/-- Each completed cell of 100 permits at most two nonpositive gains. -/
theorem paired_budget (wins : ℕ) : 98 ≤ wins ↔ 100 - wins ≤ 2 := by
  omega

/-- The effective number of bins cannot exceed the shared support.
A positive denominator excludes the all-zero weight vector. -/
theorem effective_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (h : 0 < ∑ i ∈ s, w i ^ 2) :
    (∑ i ∈ s, w i) ^ 2 / (∑ i ∈ s, w i ^ 2) ≤ s.card := by
  apply (div_le_iff₀ h).mpr
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) w

/-- A unique match consumes a distinct candidate. Later image cuts cannot
repair a catalog deficit, even if every surviving candidate matches. -/
theorem registration_veto {ι : Type*} (eligible matched : Finset ι)
    (minimum : ℕ) (subset : matched ⊆ eligible) (short : eligible.card < minimum) :
    ¬ minimum ≤ matched.card := by
  exact not_le.mpr (lt_of_le_of_lt (Finset.card_le_card subset) short)

/-- Even the relaxed five catalog bounds exclude thirty matches. The
bounds are hypotheses about the data, independent of kernel checking. -/
theorem five_sector_veto {ι : Type*} (eligible matched : Finset ι)
    (subset : matched ⊆ eligible)
    (ceiling : ℕ) (le : eligible.card ≤ ceiling)
    (bound : ceiling ∈ ([20, 28, 29, 15, 25] : List ℕ)) :
    ¬ 30 ≤ matched.card := by
  apply registration_veto eligible matched 30 subset
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bound
  omega

/-- The two families and three arms share the draw index. Each draw
contributes one mean across nineteen paired AUC differences. A zero sum
uses one of the two allowed misses in that cell. -/
theorem joint_paired_iff (gain : Fin 2 × Fin 3 → Fin 100 → Fin 19 → ℝ) :
    (∀ c, 98 ≤ (Finset.univ.filter fun d => 0 < (∑ i, gain c d i) / 19).card) ↔
    (∀ c, (Finset.univ.filter fun d => (∑ i, gain c d i) ≤ 0).card ≤ 2) := by
  apply forall_congr'
  intro c
  have counts := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun d => 0 < ∑ i, gain c d i)
  simp only [not_lt, Finset.card_univ, Fintype.card_fin] at counts
  have sign (d : Fin 100) : 0 < (∑ i, gain c d i) / 19 ↔ 0 < ∑ i, gain c d i := by
    simp
  simp only [sign]
  omega

end ConditionalSupport
