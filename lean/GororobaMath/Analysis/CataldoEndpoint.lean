/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoInputs
public import GororobaMath.Analysis.CataldoDecision

/-!
# Certified signs of the compact mismatch

The two checks evaluate four columns through index 119. The first
24 coefficients in each column certify the geometric majorant.
-/

@[expose] public section
namespace GororobaMath.Cataldo
open Fixed

/-- Lower row of two 120-term columns. Lean 4.35 checks the two rows
in 71 seconds in a standalone run including imports. -/
private theorem low_checked : accepts lowNear lowFar (-1) = true := by decide +kernel

/-- Upper row of two 120-term columns in the same 71-second run. -/
private theorem high_checked : accepts highNear highFar 1 = true := by decide +kernel

theorem compact_tests :
    EndpointTest thresholdLo (-1) ∧ EndpointTest thresholdHi 1 := by
  constructor
  · apply endpoint_test_of_streamed
    have l := accepts_sound low_near low_far (Or.inl rfl)
      (Or.inr (tail_index_gt thresholdLo)) low_checked
    rw [Int.cast_neg, Int.cast_one] at l
    exact l
  · apply endpoint_test_of_streamed
    have h := accepts_sound high_near high_far (Or.inl rfl)
      (Or.inr (tail_index_gt thresholdHi)) high_checked
    rw [Int.cast_one] at h
    exact h

theorem mismatch_root :
    ∃ C ∈ Set.Ioo thresholdLo thresholdHi, compactMismatch C = 0 := by
  have lo : compactMismatch thresholdLo < 0 := by
    simpa using endpoint_sign ⟨le_rfl, threshold_window.2.1.le⟩ compact_tests.1
  have hi : 0 < compactMismatch thresholdHi := by
    simpa using endpoint_sign ⟨threshold_window.2.1.le, le_rfl⟩ compact_tests.2
  obtain ⟨C, hc, z⟩ := intermediate_value_Icc threshold_window.2.1.le mismatch_continuous
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨lo.le, hi.le⟩)
  refine ⟨C, ⟨hc.1.lt_of_ne ?_, hc.2.lt_of_ne ?_⟩, z⟩
  · exact fun e => lo.ne (e.symm ▸ z)
  · exact fun e => hi.ne (e ▸ z.symm)

end GororobaMath.Cataldo
