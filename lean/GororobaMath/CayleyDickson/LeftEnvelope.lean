/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AssociatorWitness
public import GororobaMath.CayleyDickson.TowerModule
public import Mathlib.Algebra.Star.Rat
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic

/-!
# The associative envelope of the left tables

Convention: `Tower K k` and its basis `Tower.e K k p`, `p : BitVec k`, are those of
`GororobaMath.CayleyDickson.Tower` and `GororobaMath.CayleyDickson.TowerModule`, top bit outermost,
and `e k p * e k q` is `-e k (p ^^^ q)` when `Tower.negSign k p q` holds and `e k (p ^^^ q)`
otherwise (`Tower.e_mul_e`). `Tower.leftTable K k a` is the matrix of left multiplication by
`e k a` in that basis: column `x` holds the sign of `e k a * e k x` at row `a ^^^ x`
(`Tower.toMatrix_mulLeft_e`), with the signs of `Tower.sign`, the integer form of `Tower.negSign`,
which `ci/compare_signs.sh` compares with `cd_core.cd_sign` of gororoba-quantum at levels 3 to 6.
`Tower.leftEnvelope K k` is the subalgebra of matrices that the left tables generate.

Over a commutative ring in which `2` is a unit and at every level `k ≥ 3`, the left tables generate
the whole matrix algebra (`Tower.leftEnvelope_eq_top`). The proof builds every matrix unit from the
tables:

* `L (a ^^^ b) * (L a * L b)` is the diagonal matrix with entry `±(-1)^(assocPhase a b x)` at
  `x` (`Tower.diagonal_assocPhase_eq`), the basis form of the associator `[e a, e b, e x]`.
* `assocPhase a b 0` is `false`, and each nonzero `x` has a pair `a, b` with
  `assocPhase a b x` true (`Tower.exists_assocPhase_eq_true_of_ne_zero`), so the product over
  nonzero `x` of `(1 + (-1)^(assocPhase a b ·)) / 2` for one such pair is the coordinate
  projection onto `e 0` (`Tower.diagonal_single_zero_mem`).
* `L i * P₀ * L j` is `±` the matrix unit `E i j` (`Tower.single_one_mem`), and the matrix
  units span every matrix.

The construction uses neither the commutant nor semisimplicity; it holds over `ℚ`, over every field
of odd characteristic and over `ℤ[1/2]`. Neither hypothesis can be dropped from the general
theorem: at `k = 2` over every nontrivial commutative ring, right multiplication by `e 1` commutes
with every left table (`Tower.leftEnvelope_two_ne_top`), and over every nontrivial commutative ring
of characteristic two every sign is `1`, so the tables commute with the XOR shift by `1` at every
`k ≥ 1` (`Tower.leftEnvelope_charTwo_ne_top`). Nor can the unit `2` be weakened to a cancellable
`2`: over `ℤ` the tables generate a proper subalgebra at every `k ≥ 1`
(`Tower.leftEnvelope_int_ne_top`, by reduction mod `2`), while their commutant there is still scalar
from `k = 3` on (`Tower.commute_leftTable_iff_of_isLeftRegular` of
`GororobaMath.CayleyDickson.ScalarCommutant`, which reaches the commutant through the right
nucleus).

Left and right multiplications together generate every endomorphism from level 2 on
(`Tower.mulAlgebra_eq_top`, through sandwich maps); the left tables alone need level 3, where the
associator phases separate the coordinates.

## Main results

* `Tower.leftEnvelope_eq_top`: for `k ≥ 3` over a commutative ring in which `2` is a unit, the left
  tables generate `Matrix (BitVec k) (BitVec k) K`.
* `Tower.commute_leftTable_iff`: under the same hypotheses, a matrix commutes with every left table
  exactly when it is a scalar matrix.
* `Tower.adjoin_mulLeft_e_eq_top`: the envelope statement for the `K`-linear left multiplications
  `mulLeft K k (e K k a)` in `Module.End K (Tower K k)`, over a ring whose star is the identity.
* `Tower.adjoin_mulLeft_e_rat_eq_top`: over `ℚ`, the associative envelope of the rational left
  tables is the full matrix algebra at every level `k ≥ 3`, the envelope statement of ledger row
  A5-762 of gororoba-quantum (`docs/evidence/a5-left-table-census/README.md`, statement 2).
* `Tower.leftEnvelope_two_ne_top`, `Tower.leftEnvelope_charTwo_ne_top` and
  `Tower.leftEnvelope_int_ne_top`: the controls at the quaternions, in characteristic two and over
  `ℤ`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

section Matrices

variable {K : Type*} [CommRing K] {k : ℕ}

/-- The sign `-1` for `true` and `1` for `false`. -/
def pm (b : Bool) : K := if b then -1 else 1

theorem pm_xor (a b : Bool) : (pm (a ^^ b) : K) = pm a * pm b := by
  cases a <;> cases b <;> simp [pm]

/-- The matrix whose column `x` holds `f x` at row `a ^^^ x` and zero elsewhere. -/
def xorMono (a : BitVec k) (f : BitVec k → K) : Matrix (BitVec k) (BitVec k) K :=
  Matrix.of fun y x => if y = a ^^^ x then f x else 0

theorem xorMono_apply (a : BitVec k) (f : BitVec k → K) (y x : BitVec k) :
    xorMono a f y x = if y = a ^^^ x then f x else 0 := rfl

theorem xorMono_mul (a b : BitVec k) (f g : BitVec k → K) :
    xorMono a f * xorMono b g = xorMono (a ^^^ b) (fun x => f (b ^^^ x) * g x) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (b ^^^ x)]
  · simp only [xorMono_apply, ite_true, BitVec.xor_assoc]
    split_ifs <;> simp
  · intro z _ hz
    simp [xorMono_apply, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem smul_xorMono (c : K) (a : BitVec k) (f : BitVec k → K) :
    c • xorMono a f = xorMono a (fun x => c * f x) := by
  ext y x
  simp only [Matrix.smul_apply, xorMono_apply, smul_eq_mul, mul_ite, mul_zero]

theorem xorMono_zero (f : BitVec k → K) : xorMono 0#k f = Matrix.diagonal f := by
  ext y x
  rw [xorMono_apply, BitVec.zero_xor, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

variable (K) in
/-- The matrix of left multiplication by `e k a`: column `x` holds the sign of `e k a * e k x`
at row `a ^^^ x`. -/
def leftTable (k : ℕ) (a : BitVec k) : Matrix (BitVec k) (BitVec k) K :=
  xorMono a fun x => pm (negSign k a x)

variable (K) in
/-- The subalgebra of matrices generated by the left tables of level `k`. -/
abbrev leftEnvelope (k : ℕ) : Subalgebra K (Matrix (BitVec k) (BitVec k) K) :=
  Algebra.adjoin K (Set.range (leftTable K k))

theorem leftTable_mem (a : BitVec k) : leftTable K k a ∈ leftEnvelope K k :=
  Algebra.subset_adjoin ⟨a, rfl⟩

/-- `L (a ^^^ b) * (L a * L b)` is diagonal: its entry at `x` is `-1` raised to
`assocPhase a b x`, times a sign that does not depend on `x`. -/
theorem diagonal_assocPhase_eq (a b : BitVec k) :
    Matrix.diagonal (fun x => (pm (assocPhase a b x) : K)) =
      (pm (decide (a ^^^ b ≠ 0#k) ^^ negSign k a b) : K) •
        (leftTable K k (a ^^^ b) * (leftTable K k a * leftTable K k b)) := by
  rw [leftTable, leftTable, leftTable, xorMono_mul, xorMono_mul, BitVec.xor_self, smul_xorMono,
    xorMono_zero]
  congr 1
  funext x
  rw [assocPhase_eq, negSign_xor_right]
  generalize decide (a ^^^ b ≠ 0#k) = d
  generalize negSign k a b = s1
  generalize negSign k (a ^^^ b) x = s2
  generalize negSign k b x = s3
  generalize negSign k a (b ^^^ x) = s4
  cases d <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> norm_num [pm]

theorem diagonal_assocPhase_mem (a b : BitVec k) :
    Matrix.diagonal (fun x => (pm (assocPhase a b x) : K)) ∈ leftEnvelope K k := by
  rw [diagonal_assocPhase_eq]
  exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (leftTable_mem _)
    (Subalgebra.mul_mem _ (leftTable_mem _) (leftTable_mem _))) _

/-- The index `1#n` is nonzero from width `1` on. -/
theorem one_index_ne_zero {n : ℕ} (hn : 1 ≤ n) : (1#n : BitVec n) ≠ 0#n := by
  have h : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  intro he
  have ht := congrArg BitVec.toNat he
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht

/-- At every level `k ≥ 3` each nonzero index `x` has basis indices `a, b` whose associator phase
with `x` is true, so that `e a * (e b * e x)` is `-((e a * e b) * e x)` (`Tower.e_mul_e_mul_e`):
take `a` nonzero and distinct from `x`, and `b` from `Tower.common_witness`. -/
theorem exists_assocPhase_eq_true_of_ne_zero (hk : 3 ≤ k) {x : BitVec k} (hx : x ≠ 0#k) :
    ∃ a b : BitVec k, assocPhase a b x = true := by
  obtain ⟨a, ha, hax⟩ := other_axis (by omega) x
  obtain ⟨b, hb, -⟩ := common_witness hk a x ha hx hax
  exact ⟨a, b, hb⟩

/-- The coordinate projection onto `e 0` lies in the envelope: for one pair `a, b` per nonzero
`x` with `assocPhase a b x` true, it is the product of the diagonal idempotents
`(1 + (-1)^(assocPhase a b ·)) / 2`, each `1` at `0` and `0` at its `x`. -/
theorem diagonal_single_zero_mem (h2 : IsUnit (2 : K)) (hk : 3 ≤ k) :
    Matrix.diagonal (Pi.single (0#k) (1 : K)) ∈ leftEnvelope K k := by
  have hw : ∀ x : BitVec k, ∃ ab : BitVec k × BitVec k,
      x ≠ 0#k → assocPhase ab.1 ab.2 x = true := by
    intro x
    by_cases hx : x = 0#k
    · exact ⟨(x, x), fun h => absurd hx h⟩
    · obtain ⟨a, b, hab⟩ := exists_assocPhase_eq_true_of_ne_zero hk hx
      exact ⟨(a, b), fun _ => hab⟩
  choose w hw using hw
  obtain ⟨u, hu⟩ := h2
  let S := (leftEnvelope K k).comap (Matrix.diagonalAlgHom K)
  have hphase (a b : BitVec k) : (fun x => (pm (assocPhase a b x) : K)) ∈ S :=
    diagonal_assocPhase_mem a b
  have hprod : (∏ x ∈ Finset.univ.erase (0#k),
      (↑u⁻¹ : K) • (1 + fun y => (pm (assocPhase (w x).1 (w x).2 y) : K))) ∈ S :=
    Subalgebra.prod_mem _ fun x _ =>
      Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) (hphase _ _)) _
  have heq : (∏ x ∈ Finset.univ.erase (0#k),
      (↑u⁻¹ : K) • (1 + fun y => (pm (assocPhase (w x).1 (w x).2 y) : K))) =
        Pi.single (0#k) 1 := by
    funext y
    rw [Finset.prod_apply]
    by_cases hy : y = 0#k
    · subst hy
      rw [Pi.single_eq_same]
      refine Finset.prod_eq_one fun x _ => ?_
      rw [Pi.smul_apply, Pi.add_apply, Pi.one_apply,
        assocPhase_eq_false_of_dependent (Or.inr (Or.inr (Or.inl rfl)))]
      simp only [pm, Bool.false_eq_true, ite_false, smul_eq_mul, one_add_one_eq_two, ← hu]
      exact u.inv_mul
    · rw [Pi.single_eq_of_ne hy]
      refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩) ?_
      rw [Pi.smul_apply, Pi.add_apply, Pi.one_apply, hw y hy]
      simp [pm]
  rw [heq] at hprod
  exact hprod

/-- Each matrix unit lies in the envelope: `E i j = ±L i * P₀ * L j`, with `P₀` the coordinate
projection onto `e 0`. -/
theorem single_one_mem (h2 : IsUnit (2 : K)) (hk : 3 ≤ k) (i j : BitVec k) :
    Matrix.single i j (1 : K) ∈ leftEnvelope K k := by
  have heq : Matrix.single i j (1 : K) = (pm (negSign k j j) : K) •
      (leftTable K k i * Matrix.diagonal (Pi.single (0#k) 1) * leftTable K k j) := by
    rw [← xorMono_zero, leftTable, leftTable, xorMono_mul, xorMono_mul, smul_xorMono]
    ext y x
    rw [xorMono_apply]
    simp only [Matrix.single, Matrix.of_apply]
    by_cases hx : x = j
    · subst hx
      by_cases hy : y = i
      · subst hy
        cases negSign k x x <;> simp [negSign_zero_right, pm]
      · simp [hy, Ne.symm hy]
    · simp [Ne.symm hx]
  rw [heq]
  exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _
    (Subalgebra.mul_mem _ (leftTable_mem i) (diagonal_single_zero_mem h2 hk)) (leftTable_mem j)) _

/-- For `k ≥ 3` over a commutative ring in which `2` is a unit, the left tables generate the full
matrix algebra. -/
theorem leftEnvelope_eq_top (h2 : IsUnit (2 : K)) (hk : 3 ≤ k) : leftEnvelope K k = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
  have hs : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : K) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs]
  exact Subalgebra.smul_mem _ (single_one_mem h2 hk i j) _

/-- A matrix that commutes with every left table commutes with the whole envelope. -/
theorem leftEnvelope_le_centralizer {C : Matrix (BitVec k) (BitVec k) K}
    (hC : ∀ a, C * leftTable K k a = leftTable K k a * C) :
    leftEnvelope K k ≤ Subalgebra.centralizer K {C} := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
  rintro g rfl
  exact hC a

/-- For `k ≥ 3` over a commutative ring in which `2` is a unit, a matrix commutes with every left
table exactly when it is a scalar matrix: in one direction it commutes with every matrix unit of the
envelope, and scalar matrices commute with every matrix. -/
theorem commute_leftTable_iff (h2 : IsUnit (2 : K)) (hk : 3 ≤ k)
    (C : Matrix (BitVec k) (BitVec k) K) :
    (∀ a, C * leftTable K k a = leftTable K k a * C) ↔
      C ∈ Set.range (Matrix.scalar (BitVec k)) := by
  constructor
  · intro hC
    refine Matrix.mem_range_scalar_of_commute_single fun i j _ => ?_
    have hmem : Matrix.single i j (1 : K) ∈ Subalgebra.centralizer K {C} :=
      leftEnvelope_le_centralizer hC (single_one_mem h2 hk i j)
    exact ((Subalgebra.mem_centralizer_iff K).1 hmem C rfl).symm
  · rintro ⟨c, rfl⟩ a
    exact (Matrix.scalar_commute c (fun r => Commute.all c r) (leftTable K k a)).eq

/-- A matrix that commutes with every left table and has a nonzero entry `C i j`, `i ≠ j`, keeps the
envelope proper: a full envelope would make it commute with the matrix unit `E j j`, whose
products with `C` differ at `(i, j)`. -/
theorem leftEnvelope_ne_top_of_commute {C : Matrix (BitVec k) (BitVec k) K}
    (hC : ∀ a, C * leftTable K k a = leftTable K k a * C) {i j : BitVec k} (hij : i ≠ j)
    (hCij : C i j ≠ 0) : leftEnvelope K k ≠ ⊤ := by
  intro htop
  have hmem : Matrix.single j j (1 : K) ∈ Subalgebra.centralizer K {C} :=
    leftEnvelope_le_centralizer hC (htop ▸ Algebra.mem_top)
  have hcomm := (Subalgebra.mem_centralizer_iff K).1 hmem C rfl
  have h1 := congrFun (congrFun hcomm i) j
  rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne (1 : K) j j i j hij C,
    mul_one] at h1
  exact hCij h1

end Matrices

section Controls

/-- Control at the quaternions: right multiplication by `e 1` commutes with the four left tables
of level `2` over every nontrivial commutative ring (the basis triples of level `2` associate,
`Tower.assocPhase_two`), so the envelope is a proper subalgebra. -/
theorem leftEnvelope_two_ne_top {R : Type*} [CommRing R] [Nontrivial R] : leftEnvelope R 2 ≠ ⊤ := by
  let C : Matrix (BitVec 2) (BitVec 2) R := xorMono 1#2 fun x => pm (negSign 2 x 1#2)
  refine leftEnvelope_ne_top_of_commute (C := C) (i := 0#2) (j := 1#2) (fun a => ?_)
    (by decide) ?_
  · simp only [C, leftTable, xorMono_mul]
    rw [BitVec.xor_comm 1#2 a]
    congr 1
    funext x
    rw [← pm_xor, ← pm_xor]
    congr 1
    have h := assocPhase_two a x 1#2
    rw [assocPhase_eq, BitVec.xor_comm x 1#2] at h
    revert h
    generalize negSign 2 a x = s1
    generalize negSign 2 (a ^^^ x) 1#2 = s2
    generalize negSign 2 x 1#2 = s3
    generalize negSign 2 a (1#2 ^^^ x) = s4
    revert s1 s2 s3 s4
    decide
  · have hs : negSign 2 1#2 1#2 = true := by decide
    simp [C, xorMono_apply, hs, pm]

/-- Control in characteristic two: over a nontrivial commutative ring of characteristic two every
sign is `1`, so the XOR shift by `1` commutes with every left table at every level `k ≥ 1`, and the
envelope is a proper subalgebra. -/
theorem leftEnvelope_charTwo_ne_top {R : Type*} [CommRing R] [Nontrivial R] [CharP R 2] {k : ℕ}
    (hk : 1 ≤ k) : leftEnvelope R k ≠ ⊤ := by
  have hpm : ∀ b : Bool, (pm b : R) = 1 := by
    intro b
    cases b
    · rfl
    · exact CharTwo.neg_eq (1 : R)
  let C : Matrix (BitVec k) (BitVec k) R := xorMono 1#k fun _ => 1
  refine leftEnvelope_ne_top_of_commute (C := C) (i := 0#k) (j := 1#k) (fun a => ?_)
    (Ne.symm (one_index_ne_zero hk)) ?_
  · simp only [C, leftTable, xorMono_mul, hpm, mul_one, BitVec.xor_comm a]
  · simp [C, xorMono_apply]

/-- Reduction mod `2` sends the integer left table of `e a` to the left table of `e a` over
`ZMod 2`. -/
theorem map_leftTable_int {k : ℕ} (a : BitVec k) :
    (leftTable ℤ k a).map (Int.castRingHom (ZMod 2)) = leftTable (ZMod 2) k a := by
  ext y x
  simp only [Matrix.map_apply, leftTable, xorMono_apply, pm]
  split_ifs <;> simp

/-- Control over `ℤ`: at every level `k ≥ 1` the integer left tables generate a proper subalgebra.
Reduction mod `2` maps the integer envelope into the envelope over `ZMod 2`
(`Tower.map_leftTable_int`) and maps the integer matrices onto all matrices over `ZMod 2`, so a
full integer envelope would give a full envelope over `ZMod 2`, against
`Tower.leftEnvelope_charTwo_ne_top`. -/
theorem leftEnvelope_int_ne_top {k : ℕ} (hk : 1 ≤ k) : leftEnvelope ℤ k ≠ ⊤ := by
  intro htop
  let ρ : Matrix (BitVec k) (BitVec k) ℤ →ₐ[ℤ] Matrix (BitVec k) (BitVec k) (ZMod 2) :=
    (Int.castRingHom (ZMod 2)).mapMatrix.toIntAlgHom
  have hle : leftEnvelope ℤ k ≤ ((leftEnvelope (ZMod 2) k).restrictScalars ℤ).comap ρ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars]
    have hρ : ρ (leftTable ℤ k a) = leftTable (ZMod 2) k a := map_leftTable_int a
    rw [hρ]
    exact leftTable_mem a
  refine leftEnvelope_charTwo_ne_top (R := ZMod 2) hk (eq_top_iff.2 fun N _ => ?_)
  have hN : ρ (N.map fun z => ((ZMod.cast z : ℤ))) = N := by
    ext y x
    change (Int.castRingHom (ZMod 2)) ((ZMod.cast (N y x) : ℤ)) = N y x
    simp
  have hM := hle (show N.map (fun z => ((ZMod.cast z : ℤ))) ∈ leftEnvelope ℤ k by
    rw [htop]
    exact Algebra.mem_top)
  rw [Subalgebra.mem_comap, Subalgebra.mem_restrictScalars, hN] at hM
  exact hM

end Controls

section TowerAlgebra

variable {K : Type*} [CommRing K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- In the basis `Tower.basis`, left multiplication by `e k a` has the matrix `leftTable K k a`. -/
theorem toMatrix_mulLeft_e (a : BitVec k) :
    LinearMap.toMatrixAlgEquiv (basis K k) (mulLeft K k (e K k a)) = leftTable K k a := by
  ext y x
  rw [LinearMap.toMatrixAlgEquiv_apply, basis_apply, mulLeft_apply, e_mul_e, leftTable,
    xorMono_apply]
  by_cases h : y = a ^^^ x
  · subst h
    cases negSign k a x <;> simp [pm, repr_e]
  · have h' : ¬ a ^^^ x = y := fun h'' => h h''.symm
    cases negSign k a x <;> simp [repr_e, h', h]

/-- For `k ≥ 3` over a commutative ring with trivial star in which `2` is a unit, the left
multiplications by the basis elements generate every `K`-linear endomorphism of `Tower K k`. -/
theorem adjoin_mulLeft_e_eq_top (h2 : IsUnit (2 : K)) (hk : 3 ≤ k) :
    Algebra.adjoin K (Set.range fun a : BitVec k => mulLeft K k (e K k a)) = ⊤ := by
  let φ := LinearMap.toMatrixAlgEquiv (basis K k)
  refine eq_top_iff.2 fun f _ => ?_
  have hrange : (φ : Module.End K (Tower K k) →ₐ[K] Matrix (BitVec k) (BitVec k) K) ''
      Set.range (fun a : BitVec k => mulLeft K k (e K k a)) = Set.range (leftTable K k) := by
    rw [← Set.range_comp]
    congr 1
    funext a
    exact toMatrix_mulLeft_e a
  have hf : φ f ∈ (Algebra.adjoin K (Set.range fun a : BitVec k => mulLeft K k (e K k a))).map
      (φ : Module.End K (Tower K k) →ₐ[K] Matrix (BitVec k) (BitVec k) K) := by
    rw [AlgHom.map_adjoin, hrange]
    change φ f ∈ leftEnvelope K k
    rw [leftEnvelope_eq_top h2 hk]
    exact Algebra.mem_top
  obtain ⟨g, hg, hgf⟩ := Subalgebra.mem_map.1 hf
  rwa [φ.injective hgf] at hg

/-- Over `ℚ`, at every level `k ≥ 3`, the associative envelope of the left multiplications by the
basis elements is the full algebra of `ℚ`-linear endomorphisms, `M_(2^k)(ℚ)`. -/
theorem adjoin_mulLeft_e_rat_eq_top (hk : 3 ≤ k) :
    Algebra.adjoin ℚ (Set.range fun a : BitVec k => mulLeft ℚ k (e ℚ k a)) = ⊤ :=
  adjoin_mulLeft_e_eq_top (Ne.isUnit two_ne_zero) hk

end TowerAlgebra

end Tower

end CayleyDickson
