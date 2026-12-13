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
  simp at bound
  omega

end ConditionalSupport
