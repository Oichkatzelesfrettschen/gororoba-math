/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Low-rank separation of a half-modulus identity ambiguity

If two integer matrices differ by the half-modulus identity modulo a
power of two, their difference has full rational rank. Consequently
such matrices cannot both have rank less than half the dimension.
This is the separation lemma needed to restrict a two-class Gram
observation fiber to a low-rank input population. The fiber description
is an explicit hypothesis, not an assertion about an unspecified map.
-/

@[expose] public section

namespace LowRankObservation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise coefficient extension to the rationals. -/
def rationalMatrix (H : Matrix n n ℤ) : Matrix n n ℚ :=
  H.map fun x => (x : ℚ)

/-- Rational rank of an integer matrix. -/
noncomputable def rationalRank (H : Matrix n n ℤ) : ℕ :=
  (rationalMatrix H).rank

/-- Identity plus an even matrix has odd, hence nonzero, determinant. -/
theorem det_one_add_two_smul_ne_zero (N : Matrix n n ℤ) :
    (1 + (2 : ℤ) • N).det ≠ 0 := by
  have hmap : (1 + (2 : ℤ) • N).map (Int.castRingHom (ZMod 2)) = 1 := by
    ext i j
    change (((if i = j then 1 else 0 : ℤ) + 2 * N i j : ℤ) : ZMod 2) =
      (if i = j then 1 else 0)
    have hz : (2 : ZMod 2) = 0 := by decide
    split_ifs <;> simp [hz]
  intro h
  have hh := congrArg (fun z : ℤ => (z : ZMod 2)) h
  rw [Int.cast_det] at hh
  change (((1 + (2 : ℤ) • N).map (Int.castRingHom (ZMod 2))).det) = 0 at hh
  rw [hmap, Matrix.det_one] at hh
  exact one_ne_zero hh

omit [DecidableEq n] in
/-- Subadditivity for the rational rank of a matrix difference. -/
theorem rank_sub_le (A B : Matrix n n ℚ) :
    (A - B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A - B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    change (A - B).mulVec x ∈ _
    rw [Matrix.sub_mulVec]
    apply Submodule.sub_mem
    · exact (le_sup_left : LinearMap.range A.mulVecLin ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ⟨x, rfl⟩
    · exact (le_sup_right : LinearMap.range B.mulVecLin ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ⟨x, rfl⟩
  simp only [← Matrix.finrank_range_mulVecLin]
  exact (Submodule.finrank_mono hle).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A nonzero scalar times identity plus an even matrix has full rational rank. -/
theorem full_rank_scaled_identity (N : Matrix n n ℤ) {c : ℤ} (hc : c ≠ 0) :
    rationalRank (c • (1 + (2 : ℤ) • N)) = Fintype.card n := by
  apply Matrix.rank_of_det_ne_zero
  change ((c • (1 + (2 : ℤ) • N)).map fun x => (x : ℚ)).det ≠ 0
  rw [← Int.cast_det]
  apply Int.cast_ne_zero.mpr
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) (det_one_add_two_smul_ne_zero N)

/-- Two matrices whose difference lies in the half-modulus identity class have
rational ranks summing to at least the dimension, because that difference is
`2^k` times an invertible matrix. -/
theorem rank_sum_ge_of_half_shift (H K : Matrix n n ℤ) (k : ℕ)
    (h : ∀ i j, H i j - K i j ≡ (2 : ℤ) ^ k * (1 : Matrix n n ℤ) i j
      [ZMOD (2 : ℤ) ^ (k + 1)]) :
    Fintype.card n ≤ rationalRank H + rationalRank K := by
  have hdiv : ∀ i j, ∃ z : ℤ,
      H i j - K i j - (2 : ℤ) ^ k * (1 : Matrix n n ℤ) i j =
        (2 : ℤ) ^ (k + 1) * z := by
    intro i j
    exact (Int.modEq_iff_dvd).mp (h i j).symm
  choose entries hN using hdiv
  let N : Matrix n n ℤ := Matrix.of entries
  have hdiff : H - K = (2 : ℤ) ^ k • (1 + (2 : ℤ) • N) := by
    ext i j
    change H i j - K i j = (2 : ℤ) ^ k * ((1 : Matrix n n ℤ) i j + 2 * N i j)
    rw [mul_add, ← mul_assoc, ← pow_succ]
    exact (sub_eq_iff_eq_add.mp (hN i j)).trans (add_comm _ _)
  have hrank := full_rank_scaled_identity N (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0))
  have hmap : rationalMatrix H - rationalMatrix K = rationalMatrix (H - K) := by
    ext i j
    simp [rationalMatrix]
  have hs := rank_sub_le (rationalMatrix H) (rationalMatrix K)
  rw [hmap, hdiff] at hs
  exact hrank ▸ hs

/-- Low-rank inputs cannot realize the alternative half-modulus identity lift. -/
theorem no_half_shift_of_rank_sum_lt (H K : Matrix n n ℤ) (k : ℕ)
    (hr : rationalRank H + rationalRank K < Fintype.card n) :
    ¬ (∀ i j, H i j - K i j ≡ (2 : ℤ) ^ k * (1 : Matrix n n ℤ) i j
      [ZMOD (2 : ℤ) ^ (k + 1)]) := by
  intro h
  exact (not_le_of_gt hr) (rank_sum_ge_of_half_shift H K k h)

/-- Given the two-class fiber `hfiber`, the residues agree whenever the sum of
the rational ranks is smaller than the dimension. -/
theorem same_residues_of_two_class_fiber (H K : Matrix n n ℤ) (k : ℕ)
    (hr : rationalRank H + rationalRank K < Fintype.card n)
    (hfiber : (∀ i j, H i j ≡ K i j [ZMOD (2 : ℤ) ^ (k + 1)]) ∨
      (∀ i j, H i j - K i j ≡ (2 : ℤ) ^ k * (1 : Matrix n n ℤ) i j
        [ZMOD (2 : ℤ) ^ (k + 1)])) :
    ∀ i j, H i j ≡ K i j [ZMOD (2 : ℤ) ^ (k + 1)] := by
  rcases hfiber with h | h
  · exact h
  · exact (no_half_shift_of_rank_sum_lt H K k hr h).elim

/-- A uniform rank bound below half the dimension is sufficient. -/
theorem same_residues_of_rank_bound (H K : Matrix n n ℤ) (k r : ℕ)
    (hH : rationalRank H ≤ r) (hK : rationalRank K ≤ r)
    (hdim : 2 * r < Fintype.card n)
    (hfiber : (∀ i j, H i j ≡ K i j [ZMOD (2 : ℤ) ^ (k + 1)]) ∨
      (∀ i j, H i j - K i j ≡ (2 : ℤ) ^ k * (1 : Matrix n n ℤ) i j
        [ZMOD (2 : ℤ) ^ (k + 1)])) :
    ∀ i j, H i j ≡ K i j [ZMOD (2 : ℤ) ^ (k + 1)] := by
  exact same_residues_of_two_class_fiber H K k (by omega) hfiber

omit [DecidableEq n] in
/-- An integer outer product has rational rank at most one. -/
theorem rationalRank_vecMulVec_le (a : n → ℤ) :
    rationalRank (Matrix.vecMulVec a a) ≤ 1 := by
  have hm : rationalMatrix (Matrix.vecMulVec a a) =
      Matrix.vecMulVec (fun i => (a i : ℚ)) (fun i => (a i : ℚ)) := by
    ext i j
    simp [rationalMatrix, Matrix.vecMulVec_apply]
  unfold rationalRank
  rw [hm]
  exact Matrix.rank_vecMulVec_le _ _

/-- Given the two-class fiber `hfiber` and at least three coordinates, the
rank-one Gram matrices of `a` and `b` agree entrywise modulo `2^(k+1)`.
No primitivity, sign, nonzero-coordinate or coefficient-bound assumption
is needed to reject the half-modulus identity ambiguity. The conclusion
concerns the Gram residues, not the vectors: `a` and `-a` share them. -/
theorem rank_one_same_residues (a b : n → ℤ) (k : ℕ)
    (hdim : 2 < Fintype.card n)
    (hfiber : (∀ i j, a i * a j ≡ b i * b j [ZMOD (2 : ℤ) ^ (k + 1)]) ∨
      (∀ i j, a i * a j - b i * b j ≡
        (2 : ℤ) ^ k * (1 : Matrix n n ℤ) i j [ZMOD (2 : ℤ) ^ (k + 1)])) :
    ∀ i j, a i * a j ≡ b i * b j [ZMOD (2 : ℤ) ^ (k + 1)] := by
  exact same_residues_of_rank_bound (Matrix.vecMulVec a a) (Matrix.vecMulVec b b) k 1
    (rationalRank_vecMulVec_le a) (rationalRank_vecMulVec_le b) hdim hfiber

end LowRankObservation
