/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DivisionLevels
public import GororobaMath.CayleyDickson.ScalarCommutant

/-!
# The rank of the commutant of the left tables: `2 ^ k` at levels 1 and 2, 1 from level 3

Convention: `Tower R k` is the `k`-fold Cayley-Dickson double of `GororobaMath.CayleyDickson.Tower`
over a commutative ring `R` whose star is the identity (`TrivialStar R`), with the basis
`Tower.e R k p` indexed by `p : BitVec k`. `Tower.leftCommutant R k` is the centralizer, in
`Module.End R (Tower R k)`, of the basis left multiplications `mulLeft R k (e R k i)`, and
`Tower.leftTable K k a` is the matrix of `mulLeft K k (e K k a)` in the basis
(`Tower.toMatrix_mulLeft_e`).

An endomorphism commutes with every basis left multiplication if and only if it is right
multiplication by its value at the unit and that value lies in the right nucleus
(`Tower.commutes_mulLeft_e_iff`). At levels `k ≤ 2` the product is associative
(`Tower.mul_assoc_of_le_two`), so the right nucleus is the whole algebra and the commutant is the
image of `x ↦ mulRight R k x`. That map is injective, since `mulRight R k x 1 = x`, so the
commutant has the rank of the algebra, `2 ^ k`, over every nontrivial commutative ring. From
level 3 on the right nucleus is the scalars once `2` is cancellable, so the commutant is the scalar
matrices (`Tower.commute_leftTable_iff_of_isLeftRegular`) and, over a nontrivial ring, has rank 1
(`Tower.finrank_leftTable_centralizer_of_isLeftRegular`).

## Main results

* `Tower.mem_leftCommutant_iff_of_le_two`: at `k ≤ 2`, `f` lies in the commutant iff
  `f = mulRight R k (f 1)`.
* `Tower.leftCommutant_toSubmodule_of_le_two`: at `k ≤ 2` the commutant is the range of
  `Tower.mulRightLin`.
* `Tower.finrank_leftCommutant_of_le_two`: at `k ≤ 2` the commutant has rank `2 ^ k`.
* `Tower.finrank_leftTable_centralizer_of_le_two`: the matrix form, the centralizer of the left
  tables has rank `2 ^ k` at `k ≤ 2`.
* `Tower.finrank_leftTable_centralizer_of_isLeftRegular`: from level 3 on, over every nontrivial
  commutative ring in which `2` is left-regular, the centralizer of the left tables has rank 1.
* `Tower.finrank_leftTable_centralizer_rat_one` and `Tower.finrank_leftTable_centralizer_rat_two`:
  over `ℚ` the commutant of the left tables has dimension 2 at level 1 and 4 at level 2.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

section Commutant

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]

/-- Right multiplication as an `R`-linear map from `Tower R k` into its endomorphisms. -/
def mulRightLin (k : ℕ) : Tower R k →ₗ[R] Module.End R (Tower R k) where
  toFun := mulRight R k
  map_add' x y := LinearMap.ext fun z => by
    simp only [mulRight_apply, LinearMap.add_apply, mul_add]
  map_smul' r x := LinearMap.ext fun z => by
    simp only [mulRight_apply, LinearMap.smul_apply, RingHom.id_apply, mul_smul_comm']

@[simp] theorem mulRightLin_apply {k : ℕ} (x : Tower R k) : mulRightLin k x = mulRight R k x :=
  rfl

/-- `x ↦ mulRight R k x` is injective: evaluation at the unit returns `x`. -/
theorem mulRightLin_injective (k : ℕ) : Function.Injective (mulRightLin (R := R) k) := by
  intro x y h
  have h1 := LinearMap.congr_fun h 1
  simpa only [mulRightLin_apply, mulRight_apply, one_mul] using h1

variable (R) in
/-- The commutant of the basis left multiplications of `Tower R k`. -/
abbrev leftCommutant (k : ℕ) : Subalgebra R (Module.End R (Tower R k)) :=
  Subalgebra.centralizer R (Set.range fun i => mulLeft R k (e R k i))

/-- Membership in the commutant, read pointwise on the basis left multiplications. -/
theorem mem_leftCommutant_iff {k : ℕ} (f : Module.End R (Tower R k)) :
    f ∈ leftCommutant R k ↔ ∀ i y, f (e R k i * y) = e R k i * f y := by
  simp only [leftCommutant, Subalgebra.mem_centralizer_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun i => ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun y => ?_
  simp only [Module.End.mul_apply, mulLeft_apply]
  exact eq_comm

/-- At levels `k ≤ 2` an endomorphism lies in the commutant iff it is right multiplication by its
value at the unit. -/
theorem mem_leftCommutant_iff_of_le_two {k : ℕ} (hk : k ≤ 2) (f : Module.End R (Tower R k)) :
    f ∈ leftCommutant R k ↔ f = mulRight R k (f 1) := by
  rw [mem_leftCommutant_iff, commutes_mulLeft_e_iff]
  exact and_iff_left fun x y => mul_assoc_of_le_two hk x y (f 1)

/-- At levels `k ≤ 2` the commutant is the range of right multiplication. -/
theorem leftCommutant_toSubmodule_of_le_two {k : ℕ} (hk : k ≤ 2) :
    Subalgebra.toSubmodule (leftCommutant R k) = LinearMap.range (mulRightLin (R := R) k) := by
  ext f
  rw [Subalgebra.mem_toSubmodule, mem_leftCommutant_iff_of_le_two hk, LinearMap.mem_range]
  constructor
  · intro h
    exact ⟨f 1, h.symm⟩
  · rintro ⟨x, rfl⟩
    simp only [mulRightLin_apply, mulRight_apply, one_mul]

/-- At levels `k ≤ 2` the commutant of the basis left multiplications has rank `2 ^ k` over every
nontrivial commutative ring. -/
theorem finrank_leftCommutant_of_le_two [Nontrivial R] {k : ℕ} (hk : k ≤ 2) :
    Module.finrank R (leftCommutant R k) = 2 ^ k := by
  rw [← Subalgebra.finrank_toSubmodule, leftCommutant_toSubmodule_of_le_two hk,
    ← (LinearEquiv.ofInjective _ (mulRightLin_injective (R := R) k)).finrank_eq, finrank_eq]

end Commutant

section Matrices

variable {K : Type u} [CommRing K]

/-- The matrix form at levels `k ≤ 2`: the centralizer of the left tables has rank `2 ^ k` over
every nontrivial commutative ring. -/
theorem finrank_leftTable_centralizer_of_le_two [Nontrivial K] {k : ℕ} (hk : k ≤ 2) :
    Module.finrank K (Subalgebra.centralizer K (Set.range (leftTable K k))) = 2 ^ k := by
  let : StarRing K := starRingOfComm
  have : TrivialStar K := ⟨fun _ => rfl⟩
  have hmem (f : Module.End K (Tower K k)) :
      LinearMap.toMatrixAlgEquiv (basis K k) f ∈
          Subalgebra.centralizer K (Set.range (leftTable K k)) ↔
        f ∈ leftCommutant K k := by
    simp only [leftCommutant, Subalgebra.mem_centralizer_iff, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    refine forall_congr' fun a => ?_
    rw [← toMatrix_mulLeft_e a, ← map_mul, ← map_mul,
      (LinearMap.toMatrixAlgEquiv (basis K k)).injective.eq_iff]
  have hsub : Subalgebra.toSubmodule (Subalgebra.centralizer K (Set.range (leftTable K k))) =
      (Subalgebra.toSubmodule (leftCommutant K k)).map
        (LinearMap.toMatrixAlgEquiv (basis K k)).toLinearEquiv.toLinearMap := by
    ext C
    obtain ⟨f, rfl⟩ := (LinearMap.toMatrixAlgEquiv (basis K k)).surjective C
    rw [Subalgebra.mem_toSubmodule, hmem, Submodule.mem_map]
    constructor
    · intro hf
      exact ⟨f, hf, rfl⟩
    · rintro ⟨g, hg, hgf⟩
      rwa [show g = f from (LinearMap.toMatrixAlgEquiv (basis K k)).injective hgf] at hg
  rw [← Subalgebra.finrank_toSubmodule, hsub, LinearEquiv.finrank_map_eq,
    Subalgebra.finrank_toSubmodule, finrank_leftCommutant_of_le_two hk]

/-- From level 3 on, over every nontrivial commutative ring in which `2` is left-regular, the
centralizer of the left tables has rank 1: it is the scalar matrices
(`Tower.commute_leftTable_iff_of_isLeftRegular`), the injective image of `K`. -/
theorem finrank_leftTable_centralizer_of_isLeftRegular [Nontrivial K] (h2 : IsLeftRegular (2 : K))
    {k : ℕ} (hk : 3 ≤ k) :
    Module.finrank K (Subalgebra.centralizer K (Set.range (leftTable K k))) = 1 := by
  have hscalar (c : K) : Algebra.linearMap K (Matrix (BitVec k) (BitVec k) K) c =
      Matrix.scalar (BitVec k) c := by
    ext i j
    rw [Algebra.linearMap_apply, Matrix.algebraMap_matrix_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hinj : Function.Injective (Algebra.linearMap K (Matrix (BitVec k) (BitVec k) K)) := by
    intro c d h
    have h00 := congrArg (fun M : Matrix (BitVec k) (BitVec k) K => M (0#k) (0#k)) h
    simpa only [hscalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using h00
  have hsub : Subalgebra.toSubmodule (Subalgebra.centralizer K (Set.range (leftTable K k))) =
      LinearMap.range (Algebra.linearMap K (Matrix (BitVec k) (BitVec k) K)) := by
    ext C
    rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, LinearMap.mem_range]
    have hC := commute_leftTable_iff_of_isLeftRegular h2 hk C
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, hscalar] at hC ⊢
    rw [← hC]
    exact forall_congr' fun a => eq_comm
  rw [← Subalgebra.finrank_toSubmodule, hsub, ← (LinearEquiv.ofInjective _ hinj).finrank_eq,
    Module.finrank_self]

/-- Over `ℚ` the commutant of the left tables of the complex level has dimension 2. -/
theorem finrank_leftTable_centralizer_rat_one :
    Module.finrank ℚ (Subalgebra.centralizer ℚ (Set.range (leftTable ℚ 1))) = 2 :=
  finrank_leftTable_centralizer_of_le_two (by norm_num)

/-- Over `ℚ` the commutant of the left tables of the quaternion level has dimension 4. -/
theorem finrank_leftTable_centralizer_rat_two :
    Module.finrank ℚ (Subalgebra.centralizer ℚ (Set.range (leftTable ℚ 2))) = 4 :=
  finrank_leftTable_centralizer_of_le_two (by norm_num)

end Matrices

end Tower

end CayleyDickson
