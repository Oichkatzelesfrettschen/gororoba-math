/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Koebisu
public import GororobaMath.CayleyDickson.AnnihilatorMaximum
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The degree-fourteen determinant factor as a coordinate polynomial

Koebisu, arXiv 2608.08232v1, Proposition 3.4 and Theorem 5.3.
Evaluation in the tower basis identifies the symbolic matrix with left
multiplication. Polynomial extensionality over the reals transports
the pointwise identity. Evaluation at one fixes the sign and rules
out the zero polynomial.
-/

@[expose] public section

namespace CayleyDickson.Tower.Koebisu

open Finset Matrix MvPolynomial

noncomputable section

abbrev Poly := MvPolynomial (BitVec 5) ℝ

def normPoly : Poly := ∑ i, X i ^ 2

def leftPoly : Matrix (BitVec 5) (BitVec 5) Poly :=
  Matrix.of fun i j => ∑ b, X b * C ((basis ℝ 5).repr (e ℝ 5 b * e ℝ 5 j) i)

def rawGram : Matrix (BitVec 5) (BitVec 5) Poly := leftPolyᵀ * leftPoly

def momentPoly (n : ℕ) : Poly :=
  C (4 : ℝ)⁻¹ * (rawGram ^ n).trace - normPoly ^ n

def elementary (n : ℕ) : Poly :=
  if n = 0 then 1 else
    C (n : ℝ)⁻¹ * (C ((-1 : ℝ) ^ (n + 1)) *
      ∑ p ∈ antidiagonal n, if _h : p.1 < n then
        C ((-1 : ℝ) ^ p.1) * elementary p.1 * momentPoly p.2 else 0)
termination_by n

theorem norm_eval (a : Tower ℝ 5) :
    eval ((basis ℝ 5).equivFun a) normPoly = dot 5 a a := by
  simp only [normPoly, map_sum, map_mul, eval_X, Module.Basis.equivFun_apply,
    dot_eq_sum_repr, sq]

theorem left_eval (a : Tower ℝ 5) :
    (eval ((basis ℝ 5).equivFun a)).mapMatrix leftPoly =
      LinearMap.toMatrix (basis ℝ 5) (basis ℝ 5) (mulLeft ℝ 5 a) := by
  ext i j
  change eval _ (∑ b, X b * C ((basis ℝ 5).repr (e ℝ 5 b * e ℝ 5 j) i)) = _
  simp only [map_sum, map_mul, eval_X, eval_C, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_apply, mulLeft_apply, basis_apply]
  let f := (basis ℝ 5).coord i ∘ₗ mulRight ℝ 5 (e ℝ 5 j)
  have he := congrArg f ((basis ℝ 5).sum_repr a)
  simp only [map_sum, map_smul, smul_eq_mul, basis_apply] at he
  exact he

theorem moment_eval (a : Tower ℝ 5) (n : ℕ) :
    eval ((basis ℝ 5).equivFun a) (momentPoly n) = q a n := by
  let f := eval ((basis ℝ 5).equivFun a)
  have he : f.mapMatrix rawGram = gram a := by
    rw [rawGram, map_mul]
    change (f.mapMatrix leftPoly)ᵀ * f.mapMatrix leftPoly = _
    rw [show f.mapMatrix leftPoly = _ from left_eval a]
    rfl
  rw [momentPoly, map_sub, map_mul, eval_C, map_pow, norm_eval, AddMonoidHom.map_trace]
  change (4 : ℝ)⁻¹ * (f.mapMatrix (rawGram ^ n)).trace - _ = _
  rw [map_pow, he, q, div_eq_inv_mul]

theorem elementary_eval (a : Tower ℝ 5) (n : ℕ) :
    eval ((basis ℝ 5).equivFun a) (elementary n) = newton (q a) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [elementary, newton]
    split
    · exact map_one _
    rw [map_mul, eval_C, map_mul, eval_C, map_sum, div_eq_inv_mul]
    congr 2
    refine sum_congr rfl fun p _ => ?_
    split <;> rename_i hp
    · rw [map_mul, map_mul, eval_C, ih _ hp, moment_eval]
    · exact map_zero _

theorem polynomial_identity :
    leftPoly.det = normPoly ^ 2 * elementary 7 ^ 2 := by
  apply MvPolynomial.funext
  intro x
  obtain ⟨a, rfl⟩ := (basis ℝ 5).equivFun.surjective x
  rw [RingHom.map_det, left_eval, LinearMap.det_toMatrix, map_mul, map_pow, map_pow,
    norm_eval, elementary_eval]
  exact determinant a

theorem norm_degree : normPoly.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).pow 2

theorem left_degree (i j : BitVec 5) : (leftPoly i j).IsHomogeneous 1 := by
  rw [leftPoly, Matrix.of_apply]
  exact IsHomogeneous.sum _ _ _ fun b _ => (isHomogeneous_X ℝ b).mul (isHomogeneous_C (BitVec 5) _)

theorem raw_degree (i j : BitVec 5) : (rawGram i j).IsHomogeneous 2 := by
  rw [rawGram, Matrix.mul_apply]
  exact IsHomogeneous.sum _ _ _ fun b _ => (left_degree b i).mul (left_degree b j)

theorem power_degree (n : ℕ) (i j : BitVec 5) :
    ((rawGram ^ n) i j).IsHomogeneous (2 * n) := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.mul_zero]
    split
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Nat.mul_succ]
    exact IsHomogeneous.sum _ _ _ fun b _ => (ih i b).mul (raw_degree b j)

theorem moment_degree (n : ℕ) : (momentPoly n).IsHomogeneous (2 * n) := by
  have h : (rawGram ^ n).trace.IsHomogeneous (2 * n) :=
    IsHomogeneous.sum _ _ _ fun i _ => power_degree n i i
  exact IsHomogeneous.sub (by simpa only [zero_add] using
    (isHomogeneous_C (BitVec 5) ((4 : ℝ)⁻¹)).mul h) (norm_degree.pow n)

private theorem scale_degree {n : ℕ} (r : ℝ) {p : Poly} (h : p.IsHomogeneous n) :
    (C r * p).IsHomogeneous n := by
  simpa only [zero_add] using (isHomogeneous_C (BitVec 5) r).mul h

theorem elementary_degree (n : ℕ) : (elementary n).IsHomogeneous (2 * n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [elementary]
    split
    · subst n
      exact isHomogeneous_one _ _
    apply scale_degree
    apply scale_degree
    refine IsHomogeneous.sum _ _ _ fun p hp => ?_
    split <;> rename_i h
    · have he : p.1 + p.2 = n := by simpa using hp
      have hh :=
        ((isHomogeneous_C (BitVec 5) ((-1 : ℝ) ^ p.1)).mul (ih p.1 h)).mul (moment_degree p.2)
      rw [show 0 + 2 * p.1 + 2 * p.2 = 2 * n by omega] at hh
      exact hh
    · exact isHomogeneous_zero _ _ _

theorem normalized_at_one : D14 1 = 1 := by
  have hm : mulLeft ℝ 5 (1 : Tower ℝ 5) = LinearMap.id := by
    ext x
    rw [mulLeft_apply, one_mul, LinearMap.id_apply]
  have hq : q 1 = powerSum (Multiset.replicate 7 1) := by
    funext n
    rw [q, gram, hm, LinearMap.toMatrix_id, transpose_one, one_mul, one_pow,
      dot_one_right, re_one, one_pow, trace_one, Fintype.card_congr BitVec.equivFin.toEquiv,
      Fintype.card_fin, powerSum, Multiset.map_replicate, Multiset.sum_replicate]
    norm_num
  rw [D14, hq]
  simpa using newton_top (Multiset.replicate 7 1)

theorem degree_fourteen : (elementary 7).totalDegree = 14 := by
  apply (elementary_degree 7).totalDegree
  intro hz
  have h := normalized_at_one
  rw [D14, ← elementary_eval, hz, map_zero] at h
  exact zero_ne_one h

theorem zero_iff_singular {a : Tower ℝ 5} (ha : a ≠ 0) :
    D14 a = 0 ↔ LinearMap.ker (mulLeft ℝ 5 a) ≠ ⊥ := by
  have hn : dot 5 a a ≠ 0 :=
    fun e => ha (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) e)
  rw [← LinearMap.det_eq_zero_iff_ker_ne_bot, determinant, mul_eq_zero]
  simp [hn]

theorem singular_witness : ∃ a : Tower ℝ 5, a ≠ 0 ∧ D14 a = 0 ∧
    Module.finrank ℝ (LinearMap.ker (mulLeft ℝ 5 a)) = 16 := by
  obtain ⟨a, ha, _, _, hd⟩ := exists_maximal_annihilator (j := 4) (by decide)
  change Module.finrank ℝ (LinearMap.ker (mulLeft ℝ 5 a)) + 20 = 36 at hd
  have hr : Module.finrank ℝ (LinearMap.ker (mulLeft ℝ 5 a)) = 16 := by omega
  refine ⟨a, ha, (zero_iff_singular ha).mpr ?_, hr⟩
  intro he
  rw [he, finrank_bot] at hr
  contradiction

end
end CayleyDickson.Tower.Koebisu
