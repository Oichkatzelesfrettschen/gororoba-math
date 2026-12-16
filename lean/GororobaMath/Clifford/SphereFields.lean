/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Clifford.ZeroEight
public import GororobaMath.CayleyDickson.Hurwitz
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The constructive Radon-Hurwitz bound

Tensoring with the grading of the eight sedenion generators adds eight
skew generators per factor of sixteen in the dimension. The odd factor
replicates the action. Evaluating the resulting matrices on the unit
sphere gives continuous orthonormal tangent fields.
-/

@[expose] public section
namespace Clifford.SphereFields

open Matrix ZeroEight CayleyDickson.Tower
open scoped Kronecker

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

structure Relations {n : ℕ} {ι : Type} (A : ι → Square n) : Prop where
  skew : ∀ i, (A i)ᵀ = -A i
  square : ∀ i, A i * A i = -1
  anti : ∀ i j, i ≠ j → A i * A j = -(A j * A i)

def family (n r : ℕ) := ∃ A : Fin r → Square n, Relations A

private def seed (n : ℕ) (i : Fin (n - 1)) : Square n :=
  fun j k => leftMulZ (BitVec.ofNat 4 (i.val + 1))
    (Fin.ofNat 16 j.val) (Fin.ofNat 16 k.val)

/-- Twelve decisions check skewness, squares and anticommutation for 0, 1, 3 and 7
generators in dimensions 1, 2, 4 and 8. Counting ordered distinct pairs gives
3784 scalar equalities. The declaration takes 12.680 s in one Lean 4.35.0
single-threaded profiler run. The largest decision takes 10.662 s in the kernel. -/
private theorem baseCase (c : ℕ) (hc : c < 4) : family (2 ^ c) (2 ^ c - 1) := by
  refine ⟨seed _, ?_⟩
  interval_cases c <;> constructor <;> decide +kernel

-- Exchange the octonion halves and conjugate both entries.
private def swap (i : Fin 16) := Fin.ofNat 16 (i.val ^^^ 8)
private def weight (i : Fin 16) : ℤ := if i.val % 8 = 0 then 1 else -1
private def grade : Square 16 := fun j k => if j = swap k then weight k else 0

/-- The 16 × 16 transpose check covers 256 entries. The declaration takes 0.073 s
and the kernel decision takes 0.069 s in the same single-threaded run. -/
private theorem grade_symm : gradeᵀ = grade := by decide +kernel

private theorem times_grade (A : Square 16) (j k : Fin 16) :
    (A * grade) j k = A j (swap k) * weight k := by
  simp [Matrix.mul_apply, grade]

/-- The swap involution and weight product each have 16 cases. Their kernel
decisions take 0.007 s and 0.014 s. The declaration takes 0.157 s. -/
private theorem grade_square : grade * grade = 1 := by
  ext j k
  rw [times_grade]
  have inv : ∀ x, swap (swap x) = x := by decide +kernel
  have wt : ∀ x, weight (swap x) * weight x = 1 := by decide +kernel
  simp [grade, inv, wt, Matrix.one_apply]

/-- The signed entry identity has 8 × 16 × 16 = 2048 cases. The kernel decision
takes 1.213 s and the declaration takes 1.346 s. -/
private theorem grade_anti (i : Fin 8) : genMat i * grade = -(grade * genMat i) := by
  have h : ∀ t j k, genMat t j (swap k) * weight k = -(weight j * genMat t (swap j) k) := by
    decide +kernel
  ext j k
  rw [times_grade, h, Matrix.neg_apply]
  congr 1
  rw [Matrix.mul_apply]
  have row (l : Fin 16) : grade j l = grade l j := congrFun (congrFun grade_symm.symm j) l
  simp_rw [row]
  simp [grade]

/-- Skewness checks 8 × 16 × 16 = 2048 entries. The kernel decision takes
0.998 s and the declaration takes 1.018 s. The other fields use ZeroEight. -/
private theorem generators : Relations genMat where
  skew := by decide +kernel
  square := genMat_sq
  anti i j h := eq_neg_of_add_eq_zero_left (genMat_anti i j h)

variable {n r m : ℕ}

private theorem neg_left (a : Square n) (b : Square m) :
    (-a) ⊗ₖ b = -(a ⊗ₖ b) := by
  ext i j
  simp [kroneckerMap_apply]

private theorem neg_right (a : Square n) (b : Square m) :
    a ⊗ₖ (-b) = -(a ⊗ₖ b) := by
  ext i j
  simp [kroneckerMap_apply]

private theorem transpose_tensor (a : Square n) (b : Square m) :
    (a ⊗ₖ b)ᵀ = aᵀ ⊗ₖ bᵀ := rfl

private theorem transport {ι : Type} (e : ι ≃ Fin r)
    (A : ι → Matrix (Fin n × Fin m) (Fin n × Fin m) ℤ)
    (hs : ∀ i, (A i)ᵀ = -A i) (hq : ∀ i, A i * A i = -1)
    (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) : family (n * m) r := by
  let f := reindexAlgEquiv ℤ ℤ (finProdFinEquiv (m := n) (n := m))
  refine ⟨fun i => f (A (e.symm i)), ?_, ?_, ?_⟩
  · intro i
    change f (A (e.symm i))ᵀ = _
    rw [hs, map_neg]
  · intro i
    rw [← map_mul, hq, map_neg, map_one]
  · intro i j h
    rw [← map_mul, ← map_mul, ha _ _ (e.symm.injective.ne h), map_neg]

theorem period (h : family n r) : family (16 * n) (8 + r) := by
  obtain ⟨A, ha⟩ := h
  refine transport finSumFinEquiv
    (Sum.elim (fun i => genMat i ⊗ₖ (1 : Square n)) (fun i => grade ⊗ₖ A i)) ?_ ?_ ?_
  · rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr, transpose_tensor,
      generators.skew, grade_symm, ha.skew, transpose_one, neg_left, neg_right]
  · rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr, ← mul_kronecker_mul,
      generators.square, grade_square, ha.square, one_mul, neg_left, neg_right, one_kronecker_one]
  · rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, ← mul_kronecker_mul,
      one_mul, mul_one]
    · rw [generators.anti i j (fun e => h (congrArg Sum.inl e)), neg_left]
    · rw [grade_anti, neg_left]
    · rw [grade_anti j, neg_left, neg_neg]
    · rw [ha.anti i j (fun e => h (congrArg Sum.inr e)), neg_right]

theorem replicate (h : family n r) (m : ℕ) : family (n * m) r := by
  obtain ⟨A, ha⟩ := h
  refine transport (Equiv.refl _) (fun i => A i ⊗ₖ (1 : Square m)) ?_ ?_ ?_
  · intro i
    rw [transpose_tensor, ha.skew, transpose_one, neg_left]
  · intro i
    rw [← mul_kronecker_mul, ha.square, one_mul, neg_left, one_kronecker_one]
  · intro i j h
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ha.anti i j h, neg_left]

private theorem powers (c d : ℕ) (hc : c < 4) :
    family (2 ^ (4 * d + c)) (2 ^ c + 8 * d - 1) := by
  induction d with
  | zero => simpa using baseCase c hc
  | succ d ih =>
    have hp : 0 < 2 ^ c := by positivity
    rw [show 4 * (d + 1) + c = 4 + (4 * d + c) by omega, pow_add,
      show 2 ^ c + 8 * (d + 1) - 1 = 8 + (2 ^ c + 8 * d - 1) by omega]
    exact period ih

theorem construction (n : ℕ) : family n (hurwitzRadon n - 1) := by
  let b := n.factorization 2
  have h := powers (b % 4) (b / 4) (by omega)
  rw [show 4 * (b / 4) + b % 4 = b by omega] at h
  have t := replicate h (n / 2 ^ b)
  rw [Nat.ordProj_mul_ordCompl_eq_self n 2] at t
  exact t

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem skew_dot (M : Matrix (Fin n) (Fin n) ℝ) (h : Mᵀ = -M) (x : Fin n → ℝ) :
    (M *ᵥ x) ⬝ᵥ x = 0 := by
  have e := dotProduct_mulVec x M x
  rw [← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm x] at e
  linarith

private theorem gram (M N : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (N *ᵥ x) ⬝ᵥ (M *ᵥ x) = ((Mᵀ * N) *ᵥ x) ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]

/-- The fields restrict real linear maps to the sphere. Pointwise orthonormality
gives independence, and the inner product with the radius vanishes. -/
theorem tangent_fields (n : ℕ) :
    ∃ V : Fin (hurwitzRadon n - 1) → Metric.sphere (0 : Space n) 1 → Space n,
      (∀ i, Continuous (V i)) ∧
      ∀ x, (∀ i, inner ℝ x.val (V i x) = 0) ∧ Orthonormal ℝ (fun i => V i x) := by
  obtain ⟨A, h⟩ := construction n
  let M := fun i => (Int.castRingHom ℝ).mapMatrix (A i)
  have hs (i) : (M i)ᵀ = -M i := by
    unfold M
    rw [← map_neg, ← h.skew]
    rfl
  refine ⟨fun i x => toEuclideanLin (M i) x.val, fun i =>
    (toEuclideanLin (M i)).continuous_of_finiteDimensional.comp continuous_subtype_val, ?_⟩
  intro x
  have hi (y z : Space n) : inner ℝ y z = z.ofLp ⬝ᵥ y.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  constructor
  · intro i
    rw [hi]
    exact skew_dot _ (hs i) _
  · rw [orthonormal_iff_ite]
    intro i j
    rw [hi]
    change (M j *ᵥ x.val.ofLp) ⬝ᵥ (M i *ᵥ x.val.ofLp) = _
    rw [gram, hs, neg_mul]
    by_cases e : i = j
    · subst j
      have sq : M i * M i = -1 := by
        unfold M
        rw [← map_mul, h.square, map_neg, map_one]
      rw [sq, neg_neg, one_mulVec, ← hi, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, one_pow, ite_eq_left rfl]
    · rw [ite_eq_right e]
      apply skew_dot
      rw [transpose_neg, transpose_mul, hs, hs, neg_mul_neg]
      unfold M
      rw [← map_mul, ← map_mul, h.anti j i (Ne.symm e), map_neg, neg_neg]

end Clifford.SphereFields
