/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LatticesAndCodes.Leech.Defs
public import GororobaMath.LinearAlgebra.LeechMinimum

/-!
# Isometric bridge between `Leech.lattice` and `Leech.leechInt`

`LatticesAndCodes/Codes/Golay.lean` defines the extended binary Golay code `Code.golay` via the
Paley matrix `[I₁₂ | B]` over `ℙ¹(𝔽₁₁)`, and `LatticesAndCodes/Leech/Defs.lean` builds the Leech
lattice `Leech.lattice` on `Leech.carrier = 2A ∪ (u + 2A) ⊆ ℤ²⁴` with bilinear form
`⟪x, y⟫ = (x ⬝ᵥ y) / 8`, proving unimodularity (`Leech.lattice_isUnimodular`), evenness
(`Leech.lattice_isEven`), and root-freeness (`Leech.lattice_no_roots`).

`LinearAlgebra/LeechMinimum.lean` defines `Leech.golay` via the cyclic polynomial
`1 + x² + x⁴ + x⁵ + x⁶ + x¹⁰ + x¹¹` plus check bit `23`, and builds `Leech.leechInt` as the vectors
`x_i = m + 2 y_i` with `y mod 2 ∈ Leech.golay` and `∑ x_i ≡ 4 m [ZMOD 8]`, scaling by `1 / √8` to
`Leech.leech ⊆ EuclideanSpace ℝ (Fin 24)`.

This module constructs an explicit coordinate permutation `golayPerm : Equiv.Perm (Fin 24)` sending
`Leech.golay` onto `Code.golay` and proves that coordinate transport `x ↦ x ∘ golayPerm` gives an
isometric `ℤ`-linear equivalence `Leech.leechInt ≃ₗ[ℤ] Leech.carrier` preserving the integer dot
product `x ⬝ᵥ y` (hence also the bilinear form `(x ⬝ᵥ y) / 8` and the Euclidean norm on
`Leech.leech`).

## Main results

* `Leech.golayPerm`: explicit coordinate permutation in `S₂₄`.
* `Leech.mem_codeGolay_comp_iff`: `c ∘ golayPerm ∈ Code.golay ↔ c ∈ Leech.golay`.
* `Leech.mem_carrier_comp_iff`: `x ∘ golayPerm ∈ Leech.carrier ↔ x ∈ Leech.leechInt`.
* `Leech.leechIntEquivCarrier`: `ℤ`-linear equivalence `Leech.leechInt ≃ₗ[ℤ] Leech.carrier`
  preserving `dotProduct` (`Leech.leechIntEquivCarrier_dotProduct`).
* `Leech.leechIntLatticeIsometry`: isometric lattice equivalence
  `Leech.leechIntLattice ≃ₗᵢ Leech.lattice`, transporting `Leech.lattice_isUnimodular`,
  `Leech.lattice_isEven`, `Leech.lattice_isPosDef`, and `Leech.lattice_no_roots` to
  `Leech.leechIntLattice_isUnimodular`, `Leech.leechIntLattice_isEven`,
  `Leech.leechIntLattice_isPosDef`, and `Leech.leechIntLattice_no_roots`.
-/

@[expose] public section

namespace Leech

open scoped Matrix

/-! ### The coordinate permutation between the cyclic and Paley Golay codes -/

/-- Forward permutation `Fin 24 → Fin 24` pulling back cyclic `Leech.golay` words to Paley
`Code.golay` words. -/
def golayPermFun : Fin 24 → Fin 24 :=
  ![11, 15, 22, 20, 2, 10, 18, 16, 21, 9, 19, 0, 1, 3, 13, 5, 6, 12, 17, 8, 4, 7, 14, 23]

/-- Inverse of `golayPermFun`. -/
def golayPermInvFun : Fin 24 → Fin 24 :=
  ![11, 12, 4, 13, 20, 15, 16, 21, 19, 9, 5, 0, 17, 14, 22, 1, 7, 18, 6, 10, 3, 8, 2, 23]

/-- Explicit coordinate permutation `σ ∈ S₂₄` such that `c ↦ c ∘ σ` maps `Leech.golay` onto
`Code.golay`. -/
def golayPerm : Equiv.Perm (Fin 24) where
  toFun := golayPermFun
  invFun := golayPermInvFun
  left_inv := by decide
  right_inv := by decide

/-- Row coefficients over `ZMod 2` expressing each Paley generator `Code.golayEnc (Pi.single k 1)`
as a sum of permuted cyclic rows `Leech.golayRow i ∘ golayPerm`. -/
private def paleyInCyclicCoeffs (k i : Fin 12) : ZMod 2 :=
  let rows : Fin 12 → List Nat :=
    ![[1], [3, 5, 6], [1, 3, 5, 6, 7, 8, 9, 10, 11], [3, 4, 7, 8, 9],
      [2], [4, 5, 6], [1, 3, 7], [1, 4, 5],
      [1, 4, 5, 7, 8, 9, 10], [3], [1, 3, 4, 5, 6, 7, 8], [0, 1, 2, 4, 5, 6]]
  if i.1 ∈ rows k then 1 else 0

/-- Each permuted cyclic Golay row equals its Paley encoding: 288 `ZMod 2` equalities checked by
`decide`. -/
private theorem golayRow_comp_eq_enc :
    ∀ (i : Fin 12) (j : Fin 24),
      Code.golayEnc (fun k : Fin 12 => Leech.golayRow i (golayPerm (Fin.castAdd 12 k))) j =
        Leech.golayRow i (golayPerm j) := by
  decide

/-- Each Paley basis codeword equals the linear combination of permuted cyclic rows given by
`paleyInCyclicCoeffs`: 288 `ZMod 2` equalities checked by `decide`. -/
private theorem golayEnc_single_eq_sum :
    ∀ (k : Fin 12) (j : Fin 24),
      Code.golayEnc (Pi.single k 1) j =
        ∑ i : Fin 12, paleyInCyclicCoeffs k i * Leech.golayRow i (golayPerm j) := by
  decide

theorem golayRow_comp_mem_codeGolay (i : Fin 12) :
    (fun j : Fin 24 => Leech.golayRow i (golayPerm j)) ∈ Code.golay := by
  refine ⟨fun k => Leech.golayRow i (golayPerm (Fin.castAdd 12 k)), ?_⟩
  funext j
  exact golayRow_comp_eq_enc i j

theorem golayEnc_single_comp_symm_mem_golay (k : Fin 12) :
    (fun j : Fin 24 => Code.golayEnc (Pi.single k 1) (golayPerm.symm j)) ∈ Leech.golay := by
  have heq : (fun j : Fin 24 => Code.golayEnc (Pi.single k 1) (golayPerm.symm j)) =
      ∑ i : Fin 12, paleyInCyclicCoeffs k i • Leech.golayRow i := by
    funext j
    rw [golayEnc_single_eq_sum k (golayPerm.symm j)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply]
  rw [heq]
  exact Leech.golay.sum_mem fun i _ =>
    Leech.golay.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

/-- A binary word `c` lies in the cyclic Golay code `Leech.golay` iff `c ∘ golayPerm` lies in the
Paley Golay code `Code.golay`. -/
theorem mem_codeGolay_comp_iff (c : Fin 24 → ZMod 2) :
    (fun j => c (golayPerm j)) ∈ Code.golay ↔ c ∈ Leech.golay := by
  constructor
  · intro hc
    obtain ⟨x, hx⟩ := Code.mem_golay.1 hc
    have hdecomp : x = ∑ k : Fin 12, x k • Pi.single k (1 : ZMod 2) := by
      funext m
      simp [Finset.sum_apply, Pi.single_apply]
    have hgolay : Code.golayEnc x =
        ∑ k : Fin 12, x k • Code.golayEnc (Pi.single k 1) := by
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul]
    have hce : c = ∑ k : Fin 12,
        x k • (fun j => Code.golayEnc (Pi.single k 1) (golayPerm.symm j)) := by
      funext j
      have hj := congrFun hx (golayPerm.symm j)
      rw [Equiv.apply_symm_apply] at hj
      rw [← hj, hgolay]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hce]
    exact Leech.golay.sum_mem fun k _ =>
      Leech.golay.smul_mem _ (golayEnc_single_comp_symm_mem_golay k)
  · intro hc
    let φ : (Fin 24 → ZMod 2) →ₗ[ZMod 2] (Fin 24 → ZMod 2) :=
      { toFun := fun f j => f (golayPerm j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmap : Leech.golay.map φ ≤ Code.golay := by
      rw [Leech.golay, Submodule.map_span_le]
      rintro _ ⟨i, rfl⟩
      exact golayRow_comp_mem_codeGolay i
    exact hmap ⟨c, hc, rfl⟩

/-! ### Isometric equivalence between `Leech.leechInt` and `Leech.carrier` -/

private theorem one_mem_codeGolay : (fun _ : Fin 24 => (1 : ZMod 2)) ∈ Code.golay :=
  Code.one_mem_of_isSelfDual_of_isEven Code.golay_isSelfDual Code.golay_isDoublyEven.isEven

private theorem sum_comp_golayPerm (x : Fin 24 → ℤ) :
    (∑ j : Fin 24, x (golayPerm j)) = ∑ j : Fin 24, x j :=
  Equiv.sum_comp golayPerm x

/-- An integer vector `x` lies in `Leech.leechInt` iff `x ∘ golayPerm` lies in `Leech.carrier`. -/
theorem mem_carrier_comp_iff (x : Fin 24 → ℤ) :
    (fun j => x (golayPerm j)) ∈ Leech.carrier ↔ x ∈ Leech.leechInt := by
  rw [mem_leechInt]
  constructor
  · intro hx
    rcases hx with h2a | h2a
    · obtain ⟨a, ha, haeq⟩ := mem_subA2.1 h2a
      refine ⟨0, fun j => a (golayPerm.symm j), fun j => ?_, ?_, ?_⟩
      · have hje := congrFun haeq (golayPerm.symm j)
        simp only [Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at hje
        dsimp only
        omega
      · rw [← mem_codeGolay_comp_iff]
        have heq : (fun j => ((a (golayPerm.symm (golayPerm j)) : ℤ) : ZMod 2)) =
            reduceMod 2 24 a := by
          funext j
          simp [Equiv.symm_apply_apply, reduceMod_apply]
        rw [heq]
        exact ha.1
      · obtain ⟨k, hk⟩ := ha.2
        have hsum : ∑ j, x j = 2 * ∑ j, a j := by
          rw [← sum_comp_golayPerm x]
          have : (fun j => x (golayPerm j)) = (2 : ℤ) • a := haeq.symm
          rw [this, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => rfl
        rw [hsum, hk]
        change (2 * (4 * k)) % 8 = (4 * 0) % 8
        omega
    · obtain ⟨a, ha, haeq⟩ := mem_subA2.1 h2a
      let y0 : Fin 24 → ℤ := fun j => a j + if j = 0 then 2 else 0
      refine ⟨1, fun j => y0 (golayPerm.symm j), fun j => ?_, ?_, ?_⟩
      · have hje := congrFun haeq (golayPerm.symm j)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Equiv.apply_symm_apply, uVec,
          y0] at hje ⊢
        split_ifs at hje ⊢ <;> omega
      · rw [← mem_codeGolay_comp_iff]
        have heq : (fun j => ((y0 (golayPerm.symm (golayPerm j)) : ℤ) : ZMod 2)) =
            reduceMod 2 24 a := by
          have h2z : (2 : ZMod 2) = 0 := by decide
          funext j
          simp only [Equiv.symm_apply_apply, y0, reduceMod_apply, Int.cast_add]
          split_ifs <;> simp [h2z]
        rw [heq]
        exact ha.1
      · obtain ⟨k, hk⟩ := ha.2
        have hsum : ∑ j, x j = 28 + 2 * ∑ j, a j := by
          rw [← sum_comp_golayPerm x, ← sum_uVec]
          have hx_eq : ∀ j, x (golayPerm j) = uVec j + 2 * a j := fun j => by
            have hje := congrFun haeq j
            simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hje
            omega
          simp_rw [hx_eq]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum, hk]
        change (28 + 2 * (4 * k)) % 8 = (4 * 1) % 8
        omega
  · rintro ⟨m, y, hxy, hyG, hsum⟩
    have hyC : (fun j => ((y (golayPerm j) : ℤ) : ZMod 2)) ∈ Code.golay :=
      (mem_codeGolay_comp_iff (fun j => (y j : ZMod 2))).2 hyG
    rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · refine Or.inl (mem_subA2.2 ⟨fun j => q + y (golayPerm j), ⟨?_, ?_⟩, ?_⟩)
      · rw [mem_preG]
        have hred : reduceMod 2 24 (fun j => q + y (golayPerm j)) =
            ((q : ℤ) : ZMod 2) • (fun _ => (1 : ZMod 2)) +
              (fun j => ((y (golayPerm j) : ℤ) : ZMod 2)) := by
          funext j
          simp [reduceMod_apply]
        rw [hred]
        exact Code.golay.add_mem (Code.golay.smul_mem _ one_mem_codeGolay) hyC
      · have htot : ∑ j, x j = 2 * ∑ j, (q + y (golayPerm j)) := by
          rw [← sum_comp_golayPerm x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := hxy (golayPerm j)
          omega
        rw [htot, hq] at hsum
        rw [Int.ModEq] at hsum
        dsimp only
        omega
      · funext j
        have := hxy (golayPerm j)
        simp only [Pi.smul_apply, smul_eq_mul]
        omega
    · let a : Fin 24 → ℤ := fun j => q + y (golayPerm j) - if j = 0 then 2 else 0
      refine Or.inr (mem_subA2.2 ⟨a, ⟨?_, ?_⟩, ?_⟩)
      · rw [mem_preG]
        have hred : reduceMod 2 24 a =
            ((q : ℤ) : ZMod 2) • (fun _ => (1 : ZMod 2)) +
              (fun j => ((y (golayPerm j) : ℤ) : ZMod 2)) := by
          have h2z : (2 : ZMod 2) = 0 := by decide
          funext j
          simp only [a, reduceMod_apply, Int.cast_sub, Int.cast_add, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, mul_one]
          split_ifs <;> simp [h2z]
        rw [hred]
        exact Code.golay.add_mem (Code.golay.smul_mem _ one_mem_codeGolay) hyC
      · have htot : ∑ j, x j = 28 + 2 * ∑ j, a j := by
          rw [← sum_comp_golayPerm x, ← sum_uVec]
          have hpt : ∀ j, x (golayPerm j) = uVec j + 2 * a j := fun j => by
            have := hxy (golayPerm j)
            simp only [uVec, a]
            split_ifs <;> omega
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [htot, hq] at hsum
        change (28 + 2 * ∑ j, a j) % 8 = (4 * (2 * q + 1)) % 8 at hsum
        omega
      · funext j
        have := hxy (golayPerm j)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, uVec, a]
        split_ifs <;> omega

/-- Isometric `ℤ`-linear equivalence `Leech.leechInt ≃ₗ[ℤ] Leech.carrier` induced by coordinate
permutation `golayPerm`. -/
def leechIntEquivCarrier : Leech.leechInt ≃ₗ[ℤ] Leech.carrier where
  toFun x := ⟨fun j => x.1 (golayPerm j), (mem_carrier_comp_iff x.1).2 x.2⟩
  invFun y := ⟨fun j => y.1 (golayPerm.symm j),
    (mem_carrier_comp_iff _).1 (by
      have heq : (fun j => y.1 (golayPerm.symm (golayPerm j))) = y.1 := by
        funext j; simp
      rw [heq]; exact y.2)⟩
  left_inv x := by
    ext j
    simp
  right_inv y := by
    ext j
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `leechIntEquivCarrier` preserves the integer dot product `x ⬝ᵥ y`. -/
theorem leechIntEquivCarrier_dotProduct (x y : Leech.leechInt) :
    (leechIntEquivCarrier x : Fin 24 → ℤ) ⬝ᵥ (leechIntEquivCarrier y : Fin 24 → ℤ) =
      (x : Fin 24 → ℤ) ⬝ᵥ (y : Fin 24 → ℤ) := by
  change (∑ j : Fin 24, (x : Fin 24 → ℤ) (golayPerm j) * (y : Fin 24 → ℤ) (golayPerm j)) =
    ∑ j : Fin 24, (x : Fin 24 → ℤ) j * (y : Fin 24 → ℤ) j
  exact Equiv.sum_comp golayPerm (fun j => (x : Fin 24 → ℤ) j * (y : Fin 24 → ℤ) j)

/-- `Leech.leechInt` bundled as an `IntegralLattice` with bilinear form `(x ⬝ᵥ y) / 8`, proved
isometric to `Leech.lattice` via `golayPerm`. -/
def leechIntLattice : IntegralLattice :=
  IntegralLattice.dotLattice 8 Leech.leechInt fun x hx y hy => by
    have hdot := leechIntEquivCarrier_dotProduct ⟨x, hx⟩ ⟨y, hy⟩
    rw [← hdot]
    exact eight_dvd_dot (leechIntEquivCarrier ⟨x, hx⟩).2 (leechIntEquivCarrier ⟨y, hy⟩).2

/-- Lattice isometry `leechIntLattice ≃ₗᵢ Leech.lattice`, transporting unimodularity, evenness,
positive definiteness, and root-freeness directly from `LatticesAndCodes/Leech/Defs.lean` to
`LinearAlgebra/LeechMinimum.lean`. -/
def leechIntLatticeIsometry :
    IntegralLattice.Isom leechIntLattice Leech.lattice where
  toLinearEquiv := leechIntEquivCarrier
  map_bilin' x y := by
    let x' : Leech.leechInt := x
    let y' : Leech.leechInt := y
    change ((leechIntEquivCarrier x' : Fin 24 → ℤ) ⬝ᵥ (leechIntEquivCarrier y' : Fin 24 → ℤ)) / 8 =
      ((x' : Fin 24 → ℤ) ⬝ᵥ (y' : Fin 24 → ℤ)) / 8
    rw [leechIntEquivCarrier_dotProduct]

/-- `leechIntLattice` is unimodular, transported along `leechIntLatticeIsometry`. -/
theorem leechIntLattice_isUnimodular : leechIntLattice.IsUnimodular :=
  leechIntLatticeIsometry.symm.isUnimodular Leech.lattice_isUnimodular

/-- `leechIntLattice` is even, transported along `leechIntLatticeIsometry`. -/
theorem leechIntLattice_isEven : leechIntLattice.IsEven :=
  leechIntLatticeIsometry.symm.isEven Leech.lattice_isEven

/-- `leechIntLattice` is positive definite, transported along `leechIntLatticeIsometry`. -/
theorem leechIntLattice_isPosDef : leechIntLattice.IsPosDef :=
  leechIntLatticeIsometry.symm.isPosDef Leech.lattice_isPosDef

/-- `leechIntLattice` has no vectors of norm 2 (root-free), transported from `Leech.lattice`. -/
theorem leechIntLattice_no_roots (x : leechIntLattice) :
    IntegralLattice.normSq x ≠ 2 := by
  rw [← leechIntLatticeIsometry.map_normSq x]
  exact Leech.lattice_no_roots (leechIntLatticeIsometry x)

end Leech
