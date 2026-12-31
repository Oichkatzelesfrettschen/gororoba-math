/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFrequencyBlocks
public import GororobaMath.CayleyDickson.GramSliceAction
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Tangent lines below the trace of a power of the Gram matrix

For a unit vector `v` and `c ≥ 0` the spectral weights of `v` give
`⟨v, G ^ (k + 1) v⟩ ≥ c ^ (k + 1) + (k + 1) c ^ k (‖L v‖² - c)`. Summed over an orthonormal
basis this bounds the trace from below by an affine function of the squared lengths `‖L v‖²`, which
a mean over independent operand coordinates evaluates.
-/

@[expose] public section
noncomputable section
open Finset Module CayleyDickson CayleyDickson.Tower
open scoped InnerProductSpace Matrix
namespace GramLimit

theorem tangent_power {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (k : ℕ) :
    c ^ (k + 1) + (k + 1) * c ^ k * (x - c) ≤ x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih hx
    have p : 0 ≤ (k + 1) * c ^ k * (x - c) ^ 2 := by positivity
    calc _ ≤ x * (c ^ (k + 1) + (k + 1) * c ^ k * (x - c)) := by
          push_cast
          rw [pow_succ c (k + 1), pow_succ c k]
          linarith [p, show x * (c ^ k * c + (k + 1) * c ^ k * (x - c)) -
            (c ^ k * c * c + (k + 1 + 1) * (c ^ k * c) * (x - c)) =
              (k + 1) * c ^ k * (x - c) ^ 2 by ring]
      _ ≤ x * x ^ (k + 1) := h
      _ = _ := (pow_succ' x (k + 1)).symm

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem tangent_spectral {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (pos : ∀ v, 0 ≤ (⟪v, T v⟫_ℂ).re) {v : E} (hv : ‖v‖ = 1) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    c ^ (k + 1) + (k + 1) * c ^ k * ((⟪v, T v⟫_ℂ).re - c) ≤ (⟪v, (T ^ (k + 1)) v⟫_ℂ).re := by
  let b := hT.eigenvectorBasis rfl
  let l := hT.eigenvalues rfl
  have hl (i) : 0 ≤ l i := by
    have h := pos (b i)
    rw [hT.apply_eigenvectorBasis rfl i, inner_smul_right, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i] at h
    simpa using h
  have rp (m : ℕ) (i) : ⟪b i, (T ^ m) v⟫_ℂ = (l i : ℂ) ^ m * ⟪b i, v⟫_ℂ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ← b.repr_apply_apply,
        hT.eigenvectorBasis_apply_self_apply rfl, b.repr_apply_apply, ih, pow_succ']
      exact (mul_assoc _ _ _).symm
  have form (m : ℕ) : (⟪v, (T ^ m) v⟫_ℂ).re = ∑ i, ‖⟪b i, v⟫_ℂ‖ ^ 2 * l i ^ m := by
    rw [← b.sum_inner_mul_inner, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [rp, ← inner_conj_symm v (b i), mul_left_comm, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_comm]
  have one : ∑ i, ‖⟪b i, v⟫_ℂ‖ ^ 2 = 1 := by rw [b.sum_sq_norm_inner_right, hv, one_pow]
  have f1 := form 1
  rw [pow_one] at f1
  rw [form, f1]
  simp only [pow_one]
  calc _ = ∑ i, ‖⟪b i, v⟫_ℂ‖ ^ 2 * (c ^ (k + 1) + (k + 1) * c ^ k * (l i - c)) := by
        simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, one]
        rw [mul_sum]
        have e (i) : ‖⟪b i, v⟫_ℂ‖ ^ 2 * ((k + 1) * c ^ k * l i) =
            (k + 1) * c ^ k * (‖⟪b i, v⟫_ℂ‖ ^ 2 * l i) := by ring
        simp only [e]
        ring
    _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (tangent_power (hl i) hc k) (sq_nonneg _)

end Spectral

variable {n : ℕ}

/-- Left multiplication on complex coordinate vectors. -/
def cmul (a : Tower ℝ n) : EuclideanSpace ℂ (BitVec n) →ₗ[ℂ] EuclideanSpace ℂ (BitVec n) :=
  Matrix.toEuclideanLin ((leftMatrix a).map Complex.ofReal)

theorem cmul_apply (a : Tower ℝ n) (v : EuclideanSpace ℂ (BitVec n)) (i : BitVec n) :
    cmul a v i = ∑ j, (leftMatrix a i j : ℂ) * v j := rfl

theorem tangent_trace {ι : Type*} [Fintype ι] (a : Tower ℝ n)
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ (BitVec n))) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (k : ℕ) :
    ∑ i, (c i ^ (k + 1) + (k + 1) * c i ^ k * (‖cmul a (b i)‖ ^ 2 - c i)) ≤
      (gram a ^ (k + 1)).trace := by
  let L := (leftMatrix a).map Complex.ofReal
  let T := Matrix.toEuclideanLin ((gram a).map Complex.ofReal)
  have hL : (gram a).map Complex.ofReal = L.conjTranspose * L := by
    ext i j
    simp [gram, L, Matrix.mul_apply]
  have ht (v w) : ⟪v, T w⟫_ℂ = ⟪cmul a v, cmul a w⟫_ℂ := by
    have e : T w = LinearMap.adjoint (cmul a) (cmul a w) := by
      unfold cmul
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      apply WithLp.ofLp_injective 2
      change ((gram a).map Complex.ofReal) *ᵥ w.ofLp = L.conjTranspose *ᵥ (L *ᵥ w.ofLp)
      rw [Matrix.mulVec_mulVec, hL]
    rw [e, LinearMap.adjoint_inner_right]
  have hs : T.IsSymmetric := fun v w => by
    rw [ht, ← inner_conj_symm, ht, inner_conj_symm]
  have hq (v) : (⟪v, T v⟫_ℂ).re = ‖cmul a v‖ ^ 2 := by
    rw [ht, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    exact Complex.ofReal_re _
  have tp (m : ℕ) : T ^ m = Matrix.toEuclideanLin ((gram a ^ m).map Complex.ofReal) := by
    induction m with
    | zero =>
      ext v i
      simp [Matrix.map_one]
    | succ m ih =>
      ext v i
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ,
        show (gram a ^ m * gram a).map Complex.ofReal =
          (gram a ^ m).map Complex.ofReal * (gram a).map Complex.ofReal from
          Matrix.map_mul (f := Complex.ofRealHom)]
      change (((gram a ^ m).map Complex.ofReal) *ᵥ (((gram a).map Complex.ofReal) *ᵥ v.ofLp)) i =
        (((gram a ^ m).map Complex.ofReal * (gram a).map Complex.ofReal) *ᵥ v.ofLp) i
      rw [Matrix.mulVec_mulVec]
  have tr : (((gram a ^ (k + 1)).trace : ℝ) : ℂ) = ∑ i, ⟪b i, (T ^ (k + 1)) (b i)⟫_ℂ := by
    rw [← LinearMap.trace_eq_sum_inner, tp,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (BitVec n) ℂ), Matrix.trace,
      Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    simp [Matrix.ofLp_toLpLin]
  have re := congrArg Complex.re tr
  rw [Complex.ofReal_re, Complex.re_sum] at re
  rw [re]
  refine sum_le_sum fun i _ => ?_
  have h := tangent_spectral hs (fun v => by rw [hq]; positivity) (b.orthonormal.1 i) (hc i) k
  rwa [hq] at h

theorem cmul_add (a a' : Tower ℝ n) (v : EuclideanSpace ℂ (BitVec n)) :
    cmul (a + a') v = cmul a v + cmul a' v := by
  ext i
  rw [PiLp.add_apply]
  simp only [cmul_apply, ← sum_add_distrib, High.entry, coefficient, map_add, _root_.add_apply]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem cmul_smul (r : ℝ) (a : Tower ℝ n) (v : EuclideanSpace ℂ (BitVec n)) :
    cmul (r • a) v = r • cmul a v := by
  ext i
  rw [PiLp.smul_apply]
  simp only [cmul_apply, High.entry, coefficient, map_smul, _root_.smul_apply, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.real_smul]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- One basis operand acts as a scaled signed permutation. -/
theorem cmul_basis {a : Tower ℝ n} (p : BitVec n) (r : ℝ)
    (ha : ∀ q, coefficient a q = if q = p then r else 0) (v : EuclideanSpace ℂ (BitVec n)) :
    ‖cmul a v‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 := by
  have sg (q j : BitVec n) : ‖((sign n q j : ℝ) : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, High.sign_sq]
  have e (i) : ‖cmul a v i‖ ^ 2 = r ^ 2 * ‖v (i ^^^ p)‖ ^ 2 := by
    rw [cmul_apply, sum_eq_single (i ^^^ p)]
    · rw [High.entry, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, ha, ite_eq_left rfl,
        Complex.ofReal_mul, norm_mul, norm_mul, mul_pow, mul_pow, sg, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    · intro j _ hj
      have hn : i ^^^ j ≠ p := by
        rintro rfl
        exact hj (by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor])
      rw [High.entry, ha, ite_eq_right hn]
      simp
    · simp
  have inv : Function.Involutive fun i : BitVec n => i ^^^ p := fun i => by
    change i ^^^ p ^^^ p = i
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
  simp only [e]
  exact Equiv.sum_comp inv.toPerm fun j => r ^ 2 * ‖v j‖ ^ 2

/-- Each basis vector goes to a vector of squared length `|a|²`. -/
theorem cmul_single (a : Tower ℝ n) (j : BitVec n) :
    ‖cmul a (EuclideanSpace.single j 1)‖ ^ 2 = ∑ p, coefficient a p ^ 2 := by
  have e (i) : ‖cmul a (EuclideanSpace.single j 1) i‖ ^ 2 = coefficient a (i ^^^ j) ^ 2 := by
    rw [cmul_apply, sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    rw [PiLp.single_apply, ite_eq_left rfl, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, High.entry, mul_pow, High.sign_sq, mul_one]
  have inv : Function.Involutive fun i : BitVec n => i ^^^ j := fun i => by
    change i ^^^ j ^^^ j = i
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [e]
  exact Equiv.sum_comp inv.toPerm fun j => coefficient a j ^ 2

end GramLimit
end
