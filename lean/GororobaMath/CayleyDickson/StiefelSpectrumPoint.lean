/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SplitCoordinates

/-!
# The spectrum of one element of level 5

The element `w = 2 e_5 + 2 e_9 - e_22 + e_26` of level 5 is orthogonal to the newest unit `e_16`.
The square `M` of left multiplication by `w` satisfies `M (M + 10) (M + 20) = 0`, so its
eigenvalues are among `0`, `-10` and `-20`. The identity is one of integer matrices of order 32:
`S = M + 10` has `S³ = 100 S`. A row of `L_w` has entries only at the four index shifts of the
coordinates of `w`, and a row of `S` only at the shifts 12, 19 and 31, so each entry of a product
is a sum of at most four terms. The kernel makes six checks of 1024 entries: the matrix of `L_w`,
the zero entries of two tables, and three products. The tables pack ten bits an entry. The module
compiles in 3 s with 0.8 GB (one run, Lean 4.38.0-rc2).

## Main results

* `Tower.eigenvalue_spectrumPoint`: the three possible eigenvalues.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

namespace SpectrumPoint

open Matrix

/-- The coordinates of `w`. -/
def coordinate (m : BitVec 5) : ℤ :=
  if m = 5#5 then 2 else if m = 9#5 then 2 else if m = 22#5 then -1 else if m = 26#5 then 1 else 0

/-- The entry `(i, j)` of a table of 32 rows; every list element packs one row of 32 entries, ten
bits each, shifted by 512. The rows are listed from the first. -/
def entry (t : List ℕ) (i j : ℕ) : ℤ := (((t.getD i 0) >>> (10 * j)) % 1024 : ℕ) - 512

/-- The matrix of left multiplication by `w`. -/
def pointTable : List ℕ := [
  0x8020080200801ff80200802018020080200802008020080200802007fa00802007fa008020080200,
  0x802008020080600802007fe00802008020080200802008020080200801fe80200801fe8020080200,
  0x8020080200802008020180200801ff8020080200802008020080a008020080a00802008020080200,
  0x8020080200802007fe00802008060080200802008020080200801fe80200801fe802008020080200,
  0x801ff802008020080200802008020080201802008020080a00802008020080200802008020080a00,
  0x7fe0080200802008020080200802007fe008020080200801fe802008020080200802008020080202,
  0x80200802018020080200802008020080200802017fa00802008020080200802008020080a0080200,
  0x8020080600802008020080200802008020080600802028020080200802008020080200801fe80200,
  0x801ff8020080200802008020080200801ff80200802007fa00802008020080200802008020080a00,
  0x80600802008020080200802008020080600802008020080202802008020080200802008020080202,
  0x80200802018020080200802008020080200801ff7fa00802008020080200802008020080a0080200,
  0x802007fe0080200802008020080200802007fe00802028020080200802008020080200801fe80200,
  0x8020080200801ff80200801ff8020080200802008020080200802007fa008020080a008020080200,
  0x802008020080600802007fe008020080200802008020080200802008020280200801fe8020080200,
  0x802008020080200802018020080201802008020080200802007fa00802007fa00802008020080200,
  0x8020080200802007fe00802008060080200802008020080200802028020080202802008020080200,
  0x8020080200802007fa00802007fa00802008020080200802008020180200801ff802008020080200,
  0x8020080200802008020280200802028020080200802008020080600802007fe00802008020080200,
  0x80200802007fa00802007fa008020080200802008020080200802008020180200801ff8020080200,
  0x80200802008020280200802028020080200802008020080200802007fe0080200806008020080200,
  0x802007fa0080200802008020080200802007fa00801ff80200802008020080200802008020180200,
  0x80200802028020080200802008020080200802027fe0080200802008020080200802007fe0080200,
  0x80a0080200802008020080200802007fa008020080200802018020080200802008020080200801ff,
  0x801fe802008020080200802008020080202802008020080600802008020080200802008020080600,
  0x8020080a0080200802008020080200802007fa00801ff8020080200802008020080200801ff80200,
  0x80200801fe8020080200802008020080200802028060080200802008020080200802008060080200,
  0x80a0080200802008020080200802007fa00802008020080201802008020080200802008020080201,
  0x801fe80200802008020080200802008020280200802007fe0080200802008020080200802007fe00,
  0x80200802008020080a00802007fa0080200802008020080200801ff80200801ff802008020080200,
  0x802008020080200801fe80200802028020080200802008020080600802007fe00802008020080200,
  0x802008020080a008020080a008020080200802008020080200802008020180200802018020080200,
  0x8020080200801fe80200801fe8020080200802008020080200802007fe0080200806008020080200]

/-- The matrix `S = L_w² + 10`. -/
def squareTable : List ℕ := [
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x8020480200802008020080200802008020080200802007fa00802008020080200802008020080200,
  0x80200812008020080200802008020080200802008020880200802008020080200802008020080200,
  0x802008020080200802008020080200802008020081a0080200802008020080200802008020080200,
  0x802008020080200802007e2008020080200802008020080200802008020080200802008020080200,
  0x802008020080200802008020480200802008020080200802008020080a0080200802008020080200,
  0x80200802008020080200802007f20080200802008020080200801f88020080200802008020080200,
  0x802008020080200802008020080208802008020080200802007ea008020080200802008020080200,
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x8020080200801fc8020080200802008020080200802008020080200802008020080a008020080200,
  0x802008020080200812008020080200802008020080200802008020080200801f8802008020080200,
  0x8020080200802008020080200802008020080200802008020080200802007ea00802008020080200,
  0x7e200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x802008020080200802008020080200801fc80200802008020080200802008020080200802007fa00,
  0x802008020080200802008020080200802007f2008020080200802008020080200802008020880200,
  0x802008020880200802008020080200802008020080200802008020080200802008020081a0080200,
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x802007fa00802008020080200802008020080200801fc80200802008020080200802008020080200,
  0x8020880200802008020080200802008020080200802007f200802008020080200802008020080200,
  0x81a00802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x80200802008020080200802008020080200802008020080200802008020082200802008020080200,
  0x80200802008020080a008020080200802008020080200802008020080200801fc802008020080200,
  0x8020080200801f880200802008020080200802008020080200802008020080200812008020080200,
  0x80200802007ea0080200802008020080200802008020080200802008020080200801f88020080200,
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x802008020080200802008020080a0080200802008020080200802048020080200802008020080200,
  0x80200802008020080200801f88020080200802008020080200802007f20080200802008020080200,
  0x802008020080200802007ea008020080200802008020080200802008020080200802008020080200,
  0x80200802008020080200802008020080200802008220080200802008020080200802008020080200,
  0x802008020080200802008020080200802007fa008020080200802008020080200802008020480200,
  0x80200802008020080200802008020080208802008020080200802008020080200802008020081200,
  0x80200802008020080200802008020081a008020080200801f8802008020080200802008020080200]

/-- The matrix `S²`. -/
def fourthTable : List ℕ := [
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x80200802008020080200802008020080228802008020080200802008020080200802008020085200,
  0x80200802008020080200802008020080200762008020080200802008020080200802008025080200,
  0x80200802308020080200802008020080200802008020080200802008020080200802008920080200,
  0x80200802008c20080200802008020080200802008020080200802008020080200802408020080200,
  0x8020080200801d880200802008020080200802008020080200802008020080200852008020080200,
  0x80200802008020076200802008020080200802008020080200802008020080250802008020080200,
  0x80200802008020080200802008020080200802008020080200802008020099200802008020080200,
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x80200802008020080200802288020080200802008020080200802008520080200802008020080200,
  0x80200802008020080200802008a20080200802008020080200802508020080200802008020080200,
  0x8020080200802008020080200801d080200802008020080200892008020080200802008020080200,
  0x80200802008020080200802008020074200802008020080240802008020080200802008020080200,
  0x801d8802008020080200802008020080200802008020085200802008020080200802008020080200,
  0x802008a2008020080200802008020080200802008025080200802008020080200802008020080200,
  0x80200802008020080200802008020080200802009920080200802008020080200802008020080200,
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x8020080200802008020080200802008020085200802008020080200802008020080200801d880200,
  0x8020080200802008020080200802008025080200802008020080200802008020080200802008a200,
  0x802008020080200802008020080200892008020080200801d0802008020080200802008020080200,
  0x80200802008020080200802008024080200802008020080200742008020080200802008020080200,
  0x80200802008020080200802008520080200802008020080200802288020080200802008020080200,
  0x80200802008020080200802508020080200802008020080200802008a20080200802008020080200,
  0x80200802008020080200992008020080200802008020080200802008020080200802008020080200,
  0x80200802008020080200802008020080200802008020080200802008020080200802008020080200,
  0x802008020080200852008020080200802008020080200802008020080200801d8802008020080200,
  0x80200802008025080200802008020080200802008020080200802008020080200762008020080200,
  0x80200802008920080200802008020080200802008020080200802008020080200802308020080200,
  0x80200802408020080200802008020080200802008020080200802008020080200802008c20080200,
  0x80200852008020080200802008020080200802008022880200802008020080200802008020080200,
  0x80250802008020080200802008020080200802008020076200802008020080200802008020080200,
  0x99200802008020080200802008020080200802008020080200802008020080200802008020080200]

/-- The matrix of a table. -/
def tableMatrix (t : List ℕ) : Matrix (BitVec 5) (BitVec 5) ℤ :=
  Matrix.of fun i j => entry t i.toNat j.toNat

theorem tableMatrix_apply (t : List ℕ) (i j : BitVec 5) :
    tableMatrix t i j = entry t i.toNat j.toNat := rfl

/-- A matrix product whose left factor has entries only at the index shifts in `H`. -/
theorem mul_apply_of_shift (X Y : Matrix (BitVec 5) (BitVec 5) ℤ) (H : Finset (BitVec 5))
    (hX : ∀ i c, c ∉ H → X i (i ^^^ c) = 0) (i j : BitVec 5) :
    (X * Y) i j = ∑ c ∈ H, X i (i ^^^ c) * Y (i ^^^ c) j := by
  let g : BitVec 5 ≃ BitVec 5 :=
    ⟨fun c => i ^^^ c, fun c => i ^^^ c, xor_xor_cancel_left i, xor_xor_cancel_left i⟩
  rw [Matrix.mul_apply, ← g.sum_comp]
  exact (Finset.sum_subset (Finset.subset_univ H) fun c _ hc => by
    change X i (i ^^^ c) * _ = 0
    rw [hX i c hc, zero_mul]).symm

theorem borderedMatrix_coordinate :
    borderedMatrix coordinate coordinate = tableMatrix pointTable := by
  have h : ∀ i j : Fin 32, borderedBV coordinate coordinate (BitVec.ofFin i) (BitVec.ofFin j) =
      entry pointTable i j := by decide +kernel
  ext i j
  exact h i.toFin j.toFin

theorem pointTable_shift : ∀ i c : BitVec 5, c ∉ ({5#5, 9#5, 22#5, 26#5} : Finset (BitVec 5)) →
    tableMatrix pointTable i (i ^^^ c) = 0 := by
  have h : ∀ i c : Fin 32, c = 5 ∨ c = 9 ∨ c = 22 ∨ c = 26 ∨
      entry pointTable i (i.val ^^^ c.val) = 0 := by decide +kernel
  intro i c hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  rcases h i.toFin c.toFin with h | h | h | h | h
  · exact absurd (BitVec.eq_of_toFin_eq h) hc.1
  · exact absurd (BitVec.eq_of_toFin_eq h) hc.2.1
  · exact absurd (BitVec.eq_of_toFin_eq h) hc.2.2.1
  · exact absurd (BitVec.eq_of_toFin_eq h) hc.2.2.2
  · exact (congrArg (entry pointTable i.toNat) (BitVec.toNat_xor i c)).trans h

theorem squareTable_shift : ∀ i c : BitVec 5, c ∉ ({12#5, 19#5, 31#5} : Finset (BitVec 5)) →
    tableMatrix squareTable i (i ^^^ c) = 0 := by
  have h : ∀ i c : Fin 32, c = 12 ∨ c = 19 ∨ c = 31 ∨
      entry squareTable i (i.val ^^^ c.val) = 0 := by decide +kernel
  intro i c hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  rcases h i.toFin c.toFin with h | h | h | h
  · exact absurd (BitVec.eq_of_toFin_eq h) hc.1
  · exact absurd (BitVec.eq_of_toFin_eq h) hc.2.1
  · exact absurd (BitVec.eq_of_toFin_eq h) hc.2.2
  · exact (congrArg (entry squareTable i.toNat) (BitVec.toNat_xor i c)).trans h

/-- One entry of `L_w²` as a sum over the four shifts. -/
def leftSum (i j : ℕ) : ℤ :=
  entry pointTable i (i ^^^ 5) * entry pointTable (i ^^^ 5) j +
    (entry pointTable i (i ^^^ 9) * entry pointTable (i ^^^ 9) j +
      (entry pointTable i (i ^^^ 22) * entry pointTable (i ^^^ 22) j +
        entry pointTable i (i ^^^ 26) * entry pointTable (i ^^^ 26) j))

/-- One entry of `S t` as a sum over the three shifts. -/
def squareSum (t : List ℕ) (i j : ℕ) : ℤ :=
  entry squareTable i (i ^^^ 12) * entry t (i ^^^ 12) j +
    (entry squareTable i (i ^^^ 19) * entry t (i ^^^ 19) j +
      entry squareTable i (i ^^^ 31) * entry t (i ^^^ 31) j)

theorem left_mul (i j : BitVec 5) :
    (tableMatrix pointTable * tableMatrix pointTable) i j = leftSum i.toNat j.toNat := by
  rw [mul_apply_of_shift _ _ _ pointTable_shift, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [tableMatrix_apply, BitVec.toNat_xor]
  rfl

theorem left_mul_left : tableMatrix pointTable * tableMatrix pointTable =
    tableMatrix squareTable - (10 : ℤ) • (1 : Matrix (BitVec 5) (BitVec 5) ℤ) := by
  have h : ∀ i j : Fin 32, leftSum i j = entry squareTable i j - 10 * if i = j then 1 else 0 := by
    decide +kernel
  ext i j
  refine (left_mul i j).trans ((h i.toFin j.toFin).trans ?_)
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left (congrArg BitVec.toFin hij)]
    rfl
  · rw [ite_eq_right hij, ite_eq_right fun e => hij (BitVec.eq_of_toFin_eq e)]
    rfl

theorem square_mul (s : List ℕ) (i j : BitVec 5) :
    (tableMatrix squareTable * tableMatrix s) i j = squareSum s i.toNat j.toNat := by
  rw [mul_apply_of_shift _ _ _ squareTable_shift, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [tableMatrix_apply, BitVec.toNat_xor]
  rfl

theorem square_mul_square :
    tableMatrix squareTable * tableMatrix squareTable = tableMatrix fourthTable := by
  have h : ∀ i j : Fin 32, squareSum squareTable i j = entry fourthTable i j := by decide +kernel
  ext i j
  exact (square_mul squareTable i j).trans (h i.toFin j.toFin)

theorem square_mul_fourth :
    tableMatrix squareTable * tableMatrix fourthTable = (100 : ℤ) • tableMatrix squareTable := by
  have h : ∀ i j : Fin 32, squareSum fourthTable i j = 100 * entry squareTable i j := by
    decide +kernel
  ext i j
  exact (square_mul fourthTable i j).trans (h i.toFin j.toFin)

end SpectrumPoint

section Eigenvalue

open Matrix SpectrumPoint

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K]

/-- The eigenvalues of the square of left multiplication by `2 e_5 + 2 e_9 - e_22 + e_26` are among
`0`, `-10` and `-20`. -/
theorem eigenvalue_spectrumPoint {s : K} {v : Tower K 5} (hv : v ≠ 0)
    (h : ofVector (fun m => (coordinate m : K)) * (ofVector (fun m => (coordinate m : K)) * v) =
      s • v) : s = 0 ∨ s = -10 ∨ s = -20 := by
  set w : Tower K 5 := ofVector fun m => (coordinate m : K)
  let c : ℤ →+* K := Int.castRingHom K
  let x : BitVec 5 → K := (basis K 5).repr v
  have hx : x ≠ 0 := fun h0 => hv ((basis K 5).ext_elem fun b => by
    rw [_root_.map_zero]
    exact congrFun h0 b)
  have hA : (tableMatrix pointTable).map c =
      LinearMap.toMatrix (basis K 5) (basis K 5) (mulLeft K 5 w) := by
    rw [← borderedMatrix_self (fun m => (coordinate m : K)) (by simp [coordinate]),
      ← borderedMatrix_coordinate]
    ext i j
    exact map_borderedBV c coordinate coordinate i j
  have h1 : (tableMatrix pointTable).map c *ᵥ ((tableMatrix pointTable).map c *ᵥ x) = s • x := by
    rw [hA, LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, mulLeft_apply,
      mulLeft_apply, h, _root_.map_smul]
    rfl
  have h2 : (tableMatrix squareTable).map c *ᵥ x = (s + 10) • x := by
    have h3 := congrArg (fun M : Matrix (BitVec 5) (BitVec 5) ℤ => M.map c *ᵥ x) left_mul_left
    simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec] at h3
    rw [h1] at h3
    have h4 : (tableMatrix squareTable - (10 : ℤ) • (1 : Matrix (BitVec 5) (BitVec 5) ℤ)).map c =
        (tableMatrix squareTable).map c - (10 : K) • (1 : Matrix (BitVec 5) (BitVec 5) K) := by
      ext i j
      rw [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp [c]
    rw [h4, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h3
    rw [add_smul, h3, sub_add_cancel]
  have h5 : (tableMatrix fourthTable).map c *ᵥ x = ((s + 10) * (s + 10)) • x := by
    rw [← square_mul_square, Matrix.map_mul, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h2,
      smul_smul]
  have h6 : ((s + 10) * (s + 10) * (s + 10)) • x = (100 * (s + 10)) • x := by
    have h7 := congrArg (fun M : Matrix (BitVec 5) (BitVec 5) ℤ => M.map c *ᵥ x) square_mul_fourth
    have h8 : ((100 : ℤ) • tableMatrix squareTable).map c =
        (100 : K) • (tableMatrix squareTable).map c := by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply]
      simp [c]
    simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec] at h7
    rw [h8, h5, Matrix.mulVec_smul, h2, Matrix.smul_mulVec, h2, smul_smul, smul_smul] at h7
    exact h7
  have h9 := smul_left_injective K hx h6
  have h10 : s * ((s + 10) * (s + 20)) = 0 := by
    have h11 : (s + 10) * (s + 10) * (s + 10) = 100 * (s + 10) := h9
    linear_combination h11
  rcases mul_eq_zero.1 h10 with h | h
  · exact Or.inl h
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))

end Eigenvalue

end Tower

end CayleyDickson
