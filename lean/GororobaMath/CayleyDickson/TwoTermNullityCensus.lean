/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlignedPairEndpoints

/-!
# The census of two-term nullities at one level from the census of the level below

Convention: `e R k i` is the basis unit of `Tower R k` with index `i : BitVec k`, the top bit of the
index selects the half, and the nullity of `e i + e j` is the rank of the kernel of left
multiplication by it. Over a nontrivial commutative ring in which `2` is not a zero divisor that
rank is the aligned-pair count `N k i j` (`Tower.finrank_ker_mulLeft_e_add_e`), so the doubling
recursion of the counts (`Tower.alignedPairCount_succ_cases`) is a recursion of the nullities.

For `i` and `j` in the same half the nullity at level `k + 1` is twice that of the low parts. For
`i` and `j` in different halves it is `0` when a low part is `0` or the low parts agree, and
`2 ^ k - 4` minus twice the nullity of the low parts otherwise. Each of the four choices of the two
top bits gives one copy of the pairs of level `k`, so the number of ordered pairs with a nonzero
nullity `n` at level `k + 1` is twice the number of pairs of level `k` with `2 N = n` plus twice the
number of pairs of nonzero distinct indices with `n + 2 N + 4 = 2 ^ k`.

At level 4 the pairs of nonzero distinct indices have nullity `4` at `84` and `0` at `126` of `210`
ordered pairs. The rule gives `168`, `168` and `252` pairs of nullity `4`, `8` and `12` at level 5,
and `342` of the `930` pairs have nullity `0`.

## Main results

* `Tower.finrank_ker_mulLeft_e_add_e_succ_cases`: the recursion of the nullities.
* `Tower.alignedPairCountMultiplicity_succ`: the census rule at every level.
* `Tower.card_finrank_ker_mulLeft_e_add_e_eq`: the number of ordered pairs of a given nullity is the
  multiplicity of the aligned-pair count.
* `Tower.card_finrank_ker_level_five`: the census at level 5.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

universe u

/-- The number of ordered pairs of level `k + 1` with a nonzero count `n`, from the counts of level
`k`. -/
theorem alignedPairCountMultiplicity_succ (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    alignedPairCountMultiplicity (k + 1) n =
      2 * (Finset.univ.filter fun p : BitVec k × BitVec k =>
          2 * alignedPairCount k p.1 p.2 = n).card +
        2 * (Finset.univ.filter fun p : BitVec k × BitVec k =>
          (p.1 ≠ 0#k ∧ p.2 ≠ 0#k ∧ p.1 ≠ p.2) ∧
            n + 2 * alignedPairCount k p.1 p.2 + 4 = 2 ^ k).card := by
  have hmixed : ∀ {I J : Bool}, I ≠ J → ∀ p : BitVec k × BitVec k,
      (alignedPairCount (k + 1) (BitVec.cons I p.1) (BitVec.cons J p.2) = n ↔
        (p.1 ≠ 0#k ∧ p.2 ≠ 0#k ∧ p.1 ≠ p.2) ∧
          n + 2 * alignedPairCount k p.1 p.2 + 4 = 2 ^ k) := by
    intro I J hIJ p
    by_cases hd : p.1 = 0#k ∨ p.2 = 0#k ∨ p.1 = p.2
    · have h0 : alignedPairCount (k + 1) (BitVec.cons I p.1) (BitVec.cons J p.2) = 0 :=
        alignedPairCount_succ_eq_zero (by simpa using hIJ)
          (by simpa only [BitVec.setWidth_cons] using hd)
      rw [h0]
      constructor
      · exact fun h => absurd h.symm hn
      · rintro ⟨⟨h1, h2, h3⟩, -⟩
        exact absurd hd (by simp [h1, h2, h3])
    · simp only [not_or] at hd
      have hs := alignedPairCount_cons_mixed_add hIJ hd.1 hd.2.1 hd.2.2
      constructor
      · intro h
        exact ⟨hd, by omega⟩
      · rintro ⟨-, h⟩
        omega
  unfold alignedPairCountMultiplicity
  simp only [Finset.card_filter]
  rw [← (consPairEquiv k).sum_comp]
  simp only [Fintype.sum_prod_type (α₁ := Bool × Bool), Fintype.sum_prod_type (α₁ := Bool),
    Fintype.sum_bool, consPairEquiv, Equiv.coe_fn_mk, alignedPairCount_cons_same,
    hmixed (I := true) (J := false) (by decide), hmixed (I := false) (J := true) (by decide)]
  ring

section Nullity

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] [Nontrivial R]

/-- The recursion of the nullities of `e i + e j`: twice the nullity of the low parts for indices in
the same half, `0` for degenerate low parts in different halves, and `2 ^ k - 4` minus twice the
nullity of the low parts otherwise. -/
theorem finrank_ker_mulLeft_e_add_e_succ_cases (h2 : IsLeftRegular (2 : R)) {k : ℕ}
    (i j : BitVec (k + 1)) :
    (i.msb = j.msb ∧
        finrank R (LinearMap.ker (mulLeft R (k + 1) (e R (k + 1) i + e R (k + 1) j))) =
          2 * finrank R (LinearMap.ker
            (mulLeft R k (e R k (i.setWidth k) + e R k (j.setWidth k))))) ∨
      (i.msb ≠ j.msb ∧
        (i.setWidth k = 0#k ∨ j.setWidth k = 0#k ∨ i.setWidth k = j.setWidth k) ∧
        finrank R (LinearMap.ker (mulLeft R (k + 1) (e R (k + 1) i + e R (k + 1) j))) = 0) ∨
      (i.msb ≠ j.msb ∧
        ¬(i.setWidth k = 0#k ∨ j.setWidth k = 0#k ∨ i.setWidth k = j.setWidth k) ∧
        finrank R (LinearMap.ker (mulLeft R (k + 1) (e R (k + 1) i + e R (k + 1) j))) +
          2 * finrank R (LinearMap.ker
            (mulLeft R k (e R k (i.setWidth k) + e R k (j.setWidth k)))) + 4 = 2 ^ k) := by
  rw [finrank_ker_mulLeft_e_add_e h2, finrank_ker_mulLeft_e_add_e h2]
  exact alignedPairCount_succ_cases i j

/-- The ordered pairs `(i, j)` for which `e i + e j` has nullity `n` number
`alignedPairCountMultiplicity k n`. -/
theorem card_finrank_ker_mulLeft_e_add_e_eq (h2 : IsLeftRegular (2 : R)) (k n : ℕ) :
    (Finset.univ.filter fun p : BitVec k × BitVec k =>
      finrank R (LinearMap.ker (mulLeft R k (e R k p.1 + e R k p.2))) = n).card =
      alignedPairCountMultiplicity k n := by
  unfold alignedPairCountMultiplicity
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  rw [finrank_ker_mulLeft_e_add_e h2]

/-- **The census at level 5**, from that at level 4: `168`, `168` and `252` ordered pairs `(i, j)`
for which `e i + e j` has nullity `4`, `8` and `12`, and `342` ordered pairs of nonzero distinct
indices with nullity `0`. -/
theorem card_finrank_ker_level_five (h2 : IsLeftRegular (2 : R)) :
    (Finset.univ.filter fun p : BitVec 5 × BitVec 5 =>
        finrank R (LinearMap.ker (mulLeft R 5 (e R 5 p.1 + e R 5 p.2))) = 4).card = 168 ∧
      (Finset.univ.filter fun p : BitVec 5 × BitVec 5 =>
        finrank R (LinearMap.ker (mulLeft R 5 (e R 5 p.1 + e R 5 p.2))) = 8).card = 168 ∧
      (Finset.univ.filter fun p : BitVec 5 × BitVec 5 =>
        finrank R (LinearMap.ker (mulLeft R 5 (e R 5 p.1 + e R 5 p.2))) = 12).card = 252 ∧
      (Finset.univ.filter fun p : BitVec 5 × BitVec 5 =>
        p.1 ≠ 0#5 ∧ p.2 ≠ 0#5 ∧ p.1 ≠ p.2 ∧
          finrank R (LinearMap.ker (mulLeft R 5 (e R 5 p.1 + e R 5 p.2))) = 0).card = 342 := by
  have h84 : (Finset.univ.filter fun p : BitVec 4 × BitVec 4 =>
      alignedPairCount 4 p.1 p.2 = 4).card = 84 := alignedPairCountMultiplicity_four_four
  have hempty : ∀ (m : ℕ) (P : BitVec 4 × BitVec 4 → Prop) [DecidablePred P], ¬4 ∣ m →
      (∀ p, P p → alignedPairCount 4 p.1 p.2 = m) → (Finset.univ.filter P).card = 0 := by
    intro m P _ hm hP
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p _ hp => hm (hP p hp ▸ four_dvd_alignedPairCount 4 p.1 p.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_finrank_ker_mulLeft_e_add_e_eq h2, alignedPairCountMultiplicity_succ 4 (by decide),
      hempty 2 _ (by decide) (fun p hp => by omega)]
    have h : (Finset.univ.filter fun p : BitVec 4 × BitVec 4 =>
        (p.1 ≠ 0#4 ∧ p.2 ≠ 0#4 ∧ p.1 ≠ p.2) ∧
          4 + 2 * alignedPairCount 4 p.1 p.2 + 4 = 2 ^ 4).card = 84 := by
      refine (congrArg Finset.card (Finset.filter_congr fun p _ =>
        ⟨fun h => by omega, fun h => ⟨?_, by omega⟩⟩)).trans h84
      exact alignedPairCount_low_ne_of_ne_zero (by omega)
    rw [h]
  · rw [card_finrank_ker_mulLeft_e_add_e_eq h2, alignedPairCountMultiplicity_succ 4 (by decide),
      hempty 2 (fun p : BitVec 4 × BitVec 4 => (p.1 ≠ 0#4 ∧ p.2 ≠ 0#4 ∧ p.1 ≠ p.2) ∧
        8 + 2 * alignedPairCount 4 p.1 p.2 + 4 = 2 ^ 4) (by decide) (fun p hp => by omega)]
    have h : (Finset.univ.filter fun p : BitVec 4 × BitVec 4 =>
        2 * alignedPairCount 4 p.1 p.2 = 8).card = 84 :=
      (congrArg Finset.card (Finset.filter_congr fun p _ => by omega)).trans h84
    rw [h]
  · rw [card_finrank_ker_mulLeft_e_add_e_eq h2]
    exact alignedPairCountMultiplicity_five_twelve
  · rw [← zeroCount_five]
    unfold zeroCount zeroPred
    congr 1
    refine Finset.filter_congr fun p _ => ?_
    rw [finrank_ker_mulLeft_e_add_e h2]

end Nullity

end Tower

end CayleyDickson
