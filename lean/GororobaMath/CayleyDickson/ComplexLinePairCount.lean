/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Index pairs that meet the complex line

The basis of the Cayley-Dickson algebra of dimension `D = 2 m` is indexed by `Finset.range D`.
`CayleyDickson.Tower.re_halves_eq_zero_of_mk_mul_eq_zero` shows that a zero divisor has zero
coordinates at the indices `0` and `m`, the basis of the complex line. An unordered pair of indices
that holds `0` or `m` therefore names no two-term zero divisor `e_i ± e_j`.

## Main results

* `CayleyDickson.card_indexPairs_zero_or_half`: of the `D.choose 2` unordered index pairs,
  `D.choose 2 - (D - 2).choose 2` hold `0` or `m`, for `0 < m < D`.
* `CayleyDickson.card_indexPairs_128` and `CayleyDickson.card_indexPairs_128_zero_or_64`: at
  dimension 128 there are 8,128 pairs, and 253 of them hold index 0 or 64.
-/

@[expose] public section

namespace CayleyDickson

open Finset

/-- Among the two-element subsets of `range D`, those that hold `0` or `m` number
`D.choose 2 - (D - 2).choose 2`: the others are the two-element subsets of `range D` with `0`
and `m` erased. -/
theorem card_indexPairs_zero_or_half {D m : ℕ} (hm : 0 < m) (hD : m < D) :
    #{s ∈ (range D).powersetCard 2 | 0 ∈ s ∨ m ∈ s} = D.choose 2 - (D - 2).choose 2 := by
  have hcompl : {s ∈ (range D).powersetCard 2 | ¬(0 ∈ s ∨ m ∈ s)} =
      (((range D).erase 0).erase m).powersetCard 2 := by
    ext s
    simp only [mem_filter, mem_powersetCard, subset_erase, not_or]
    tauto
  have hm' : m ∈ (range D).erase 0 := mem_erase.2 ⟨hm.ne', mem_range.2 hD⟩
  have h0 : 0 ∈ range D := mem_range.2 (hm.trans hD)
  have hcard : #(((range D).erase 0).erase m) = D - 2 := by
    rw [card_erase_of_mem hm', card_erase_of_mem h0, card_range]
    omega
  have hsum := card_filter_add_card_filter_not (s := (range D).powersetCard 2)
    (fun s => 0 ∈ s ∨ m ∈ s)
  rw [hcompl, card_powersetCard, card_powersetCard, hcard, card_range] at hsum
  omega

/-- Dimension 128 has 8,128 unordered index pairs. -/
theorem card_indexPairs_128 : #((range 128).powersetCard 2) = 8128 := by
  rw [card_powersetCard, card_range, Nat.choose_two_right]

/-- At dimension 128, 253 of the 8,128 unordered index pairs hold index 0 or 64. -/
theorem card_indexPairs_128_zero_or_64 :
    #{s ∈ (range 128).powersetCard 2 | 0 ∈ s ∨ 64 ∈ s} = 253 := by
  rw [card_indexPairs_zero_or_half (by decide) (by decide), Nat.choose_two_right,
    Nat.choose_two_right]

end CayleyDickson
