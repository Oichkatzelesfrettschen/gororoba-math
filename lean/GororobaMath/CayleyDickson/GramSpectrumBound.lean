/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlternativityDefect
public import GororobaMath.CayleyDickson.AnnihilatorSymmetry
public import GororobaMath.CayleyDickson.LeftMulMatrix
public import GororobaMath.CayleyDickson.MomentSpectrumBound
public import GororobaMath.CayleyDickson.MulNormBound
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The quartic moment bound for the Gram matrix of left multiplication

Convention: `Tower ℝ n` carries the Cayley-Dickson product of `GororobaMath.CayleyDickson.Tower`,
`Tower.basis ℝ n` is its basis indexed by `BitVec n`, and `Tower.gram a` is the Gram matrix
`M_a = (L_a)ᵀ L_a` of left multiplication by `a` in that basis. Its eigenvalues are
`Matrix.IsHermitian.eigenvalues`, listed with multiplicity.

`CayleyDickson.sum_sq_le_of_spectrum` bounds the sum of squares of a family under four facts of
Biss, Christensen, Dugger and Isaksen (arXiv 0905.2987). For the eigenvalues of `M_a` of a unit `a`
at level `n ≥ 3`, three of them are proved here:
- the eigenvalues sum to `2 ^ n` (Proposition 3.17): the trace of `M_a`,
  `Tower.trace_transpose_mul_toMatrix_mulLeft`;
- `1` is an eigenvalue (Proposition 3.13): `M_a` maps the coordinates of `1` to those of
  `star a * a = 1`;
- every eigenvalue lies in `[0, 2 ^ n / 8]` (Corollary 4.8): an eigenvalue is the Rayleigh quotient
  `|a y| ^ 2 / |y| ^ 2` of its eigenvector, which `Tower.dot_mul_self_le` bounds.
The fourth, that every eigenspace has dimension divisible by `4` (Proposition 3.20), is the
hypothesis `h4`. The multiplicity of an eigenvalue in the list is the dimension of its eigenspace
(`LinearMap.IsSymmetric.card_filter_eigenvalues_eq`), and a family whose values all have
multiplicity divisible by `4` sums like four copies of a quarter family, which carries the block
argument of `CayleyDickson.four_mul_sum_sq_le_of_blocks` without sorting.

## Main results

* `CayleyDickson.sum_sq_le_of_four_dvd_card`: a family of `4 m` reals, `m ≥ 2`, in `[0, m / 2]`,
  with sum `4 m`, a value `1` and every multiplicity divisible by `4`, has
  `∑ x ^ 2 ≤ 2 m ^ 2 - 4 m + 8`.
* `CayleyDickson.Tower.trace_gram_mul_gram_le`: for a unit `a` at level `n ≥ 3` whose Gram matrix
  has eigenspaces of dimension divisible by `4`, `trace (M_a ^ 2) ≤ d ^ 2 / 8 - d + 8` with
  `d = 2 ^ n`.
-/

@[expose] public section

namespace CayleyDickson

open Finset Matrix

/-- A family whose values all have multiplicity divisible by `4` contains a quarter family: a set
`S` holding a quarter of each fiber, over which every function of the values sums to a quarter of
its sum over the whole family. -/
theorem exists_quarter_of_four_dvd_card {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (h4 : ∀ v : ℝ, 4 ∣ #{i | x i = v}) :
    ∃ S : Finset ι, (∀ f : ℝ → ℝ, ∑ i, f (x i) = 4 * ∑ i ∈ S, f (x i)) ∧
      ∀ i, ∃ j ∈ S, x j = x i := by
  classical
  have hT : ∀ v : ℝ, ∃ T ⊆ ({i | x i = v} : Finset ι), #T = #{i | x i = v} / 4 :=
    fun v => exists_subset_card_eq (Nat.div_le_self _ _)
  choose T hTsub hTcard using hT
  refine ⟨(univ.image x).biUnion T, fun f => ?_, fun i => ?_⟩
  · have hdisj : (↑(univ.image x) : Set ℝ).PairwiseDisjoint T := by
      intro v _ w _ hvw
      refine disjoint_left.2 fun i hv hw => hvw ?_
      have h1 := (mem_filter.1 (hTsub v hv)).2
      have h2 := (mem_filter.1 (hTsub w hw)).2
      rw [← h1, ← h2]
    rw [sum_biUnion hdisj, ← sum_fiberwise_of_maps_to (g := x) (t := univ.image x)
      (fun i _ => mem_image_of_mem x (mem_univ i)), mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have hc1 : ∑ i ∈ T v, f (x i) = #(T v) * f v := by
      rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 (hTsub v hi)).2], sum_const,
        nsmul_eq_mul]
    have hc2 : ∑ i ∈ ({i | x i = v} : Finset ι), f (x i) = #{i | x i = v} * f v := by
      rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
    rw [hc1, hc2, hTcard, ← mul_assoc]
    congr 1
    obtain ⟨q, hq⟩ := h4 v
    rw [hq, Nat.mul_div_cancel_left q (by norm_num)]
    push_cast
    ring
  · have hpos : 0 < #(T (x i)) := by
      rw [hTcard]
      obtain ⟨q, hq⟩ := h4 (x i)
      have hne : 0 < #({j | x j = x i} : Finset ι) := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, rfl⟩⟩
      omega
    obtain ⟨j, hj⟩ := card_pos.1 hpos
    exact ⟨j, mem_biUnion.2 ⟨x i, mem_image_of_mem x (mem_univ i), hj⟩,
      (mem_filter.1 (hTsub _ hj)).2⟩

/-- A family of reals in `[0, m / 2]`, `m ≥ 2`, with sum `4 m`, a value `1` and every multiplicity
divisible by `4`, satisfies `∑ x ^ 2 ≤ 2 m ^ 2 - 4 m + 8`. -/
theorem sum_sq_le_of_four_dvd_card {ι : Type*} [Fintype ι] {m : ℕ} (hm : 2 ≤ m)
    (x : ι → ℝ) (h4 : ∀ v : ℝ, 4 ∣ #{i | x i = v}) (hone : ∃ i, x i = 1)
    (hsum : ∑ i, x i = 4 * m) (hbox : ∀ i, 0 ≤ x i ∧ x i ≤ (m : ℝ) / 2) :
    ∑ i, x i ^ 2 ≤ 2 * (m : ℝ) ^ 2 - 4 * m + 8 := by
  classical
  obtain ⟨S, hS, hrep⟩ := exists_quarter_of_four_dvd_card x h4
  obtain ⟨i₀, hi₀⟩ := hone
  obtain ⟨i₁, hi₁S, hi₁⟩ := hrep i₀
  rw [hi₀] at hi₁
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsumS : ∑ i ∈ S, x i = m := by
    have h := hS id
    simp only [id] at h
    linarith
  have hs : x i₁ + ∑ i ∈ S.erase i₁, x i = ∑ i ∈ S, x i := add_sum_erase S x hi₁S
  have hs2 : x i₁ ^ 2 + ∑ i ∈ S.erase i₁, x i ^ 2 = ∑ i ∈ S, x i ^ 2 :=
    add_sum_erase S (fun i => x i ^ 2) hi₁S
  rw [hi₁, hsumS] at hs
  rw [hi₁] at hs2
  have hrest := sum_sq_le_of_box (S.erase i₁) x (c := (m : ℝ) / 2) (S := (m : ℝ) - 1)
    (fun i _ => hbox i) (by linarith) (by linarith)
  have hsq := hS (fun t => t ^ 2)
  rw [hsq, ← hs2]
  nlinarith

namespace Tower

/-- The Gram matrix `M_a = (L_a)ᵀ L_a` of left multiplication by `a` in the basis of
`Tower.basis`. -/
noncomputable def gram {n : ℕ} (a : Tower ℝ n) : Matrix (BitVec n) (BitVec n) ℝ :=
  (LinearMap.toMatrix (basis ℝ n) (basis ℝ n) (mulLeft ℝ n a)).transpose *
    LinearMap.toMatrix (basis ℝ n) (basis ℝ n) (mulLeft ℝ n a)

theorem gram_isHermitian {n : ℕ} (a : Tower ℝ n) : (gram a).IsHermitian := by
  unfold gram
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_self _

/-- The quadratic form of the Gram matrix at the coordinates of `y` is `|a y| ^ 2`. -/
theorem dotProduct_gram_mulVec {n : ℕ} (a y : Tower ℝ n) :
    (basis ℝ n).repr y ⬝ᵥ (gram a *ᵥ (basis ℝ n).repr y) = dot n (a * y) (a * y) := by
  unfold gram
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    LinearMap.toMatrix_mulVec_repr, dot_eq_sum_repr]
  rfl

theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]

/-- For a unit `a` at level `n ≥ 3` whose Gram matrix has eigenspaces of dimension divisible by
`4` (BCDI Proposition 3.20), `trace (M_a ^ 2) ≤ d ^ 2 / 8 - d + 8` with `d = 2 ^ n`. -/
theorem trace_gram_mul_gram_le {n : ℕ} (hn : 3 ≤ n) (a : Tower ℝ n) (ha : dot n a a = 1)
    (h4 : ∀ μ : ℝ,
      4 ∣ Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (gram a)) μ)) :
    (gram a * gram a).trace ≤ ((2 : ℝ) ^ n) ^ 2 / 8 - 2 ^ n + 8 := by
  classical
  set hG := gram_isHermitian a
  set ev := hG.eigenvalues
  -- the trace of the square is the sum of the squared eigenvalues
  have htr : (gram a * gram a).trace = ∑ i, ev i ^ 2 := by
    have hspec := hG.spectral_theorem
    rw [hspec, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
    simp only [SetLike.coe_mem, Unitary.star_mul_self_of_mem, RCLike.ofReal_real_eq_id,
      CompTriple.comp_eq, diagonal_mul_diagonal, one_mul, trace_diagonal, pow_two]
    rfl
  have hsum : ∑ i, ev i = 2 ^ n := by
    have h := hG.trace_eq_sum_eigenvalues
    rw [show (gram a).trace = 2 ^ n * dot n a a from trace_transpose_mul_toMatrix_mulLeft a, ha,
      mul_one] at h
    simpa using h.symm
  have hmult : ∀ v : ℝ, #{i | ev i = v} =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (gram a)) v) := by
    intro v
    rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).card_filter_eigenvalues_eq
      finrank_euclideanSpace v]
    refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i => ?_
    simp [ev, Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀]
  have hgram : gram a = LinearMap.toMatrix (basis ℝ n) (basis ℝ n) (mulLeft ℝ n (star a)) *
      LinearMap.toMatrix (basis ℝ n) (basis ℝ n) (mulLeft ℝ n a) := by
    rw [toMatrix_mulLeft_star]; rfl
  have hmulVec : ∀ y : Tower ℝ n,
      gram a *ᵥ (basis ℝ n).repr y = (basis ℝ n).repr (star a * (a * y)) := by
    intro y
    rw [hgram, ← Matrix.mulVec_mulVec, LinearMap.toMatrix_mulVec_repr,
      LinearMap.toMatrix_mulVec_repr]
    rfl
  have hone : ∃ i, ev i = 1 := by
    have h1 : (1 : Tower ℝ n) ≠ 0 := by
      intro h
      have : a = 0 := by rw [← mul_one a, h, mul_zero]
      rw [this, dot_zero_left] at ha
      exact zero_ne_one ha
    set x : EuclideanSpace ℝ (BitVec n) := WithLp.toLp 2 ⇑((basis ℝ n).repr 1) with hx
    have hxmem : x ∈ Module.End.eigenspace (Matrix.toEuclideanLin (gram a)) 1 := by
      rw [Module.End.mem_eigenspace_iff, one_smul, hx, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        hmulVec, mul_one, (mul_star_eq_dot n a).2, ha, one_smul]
    have hx0 : x ≠ 0 := by
      intro h
      apply h1
      apply (basis ℝ n).repr.injective
      rw [map_zero]
      ext j
      have := congrArg (fun z : EuclideanSpace ℝ (BitVec n) => z j) h
      simpa [hx] using this
    have hpos : 0 < #{i | ev i = 1} := by
      rw [hmult 1]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, hxmem⟩, fun h => hx0 (by
        simpa using congrArg Subtype.val h)⟩
    obtain ⟨i, hi⟩ := card_pos.1 hpos
    exact ⟨i, (mem_filter.1 hi).2⟩
  have hbox : ∀ i, 0 ≤ ev i ∧ ev i ≤ (2 : ℝ) ^ n / 8 := by
    intro i
    set v := hG.eigenvectorBasis i with hv
    set y : Tower ℝ n := (basis ℝ n).equivFun.symm (WithLp.ofLp v) with hy
    have hrepr : ⇑((basis ℝ n).repr y) = WithLp.ofLp v := by
      rw [← Module.Basis.equivFun_apply, hy, LinearEquiv.apply_symm_apply]
    have hev : ev i = dot n (a * y) (a * y) := by
      rw [← dotProduct_gram_mulVec, hrepr]
      change hG.eigenvalues i = _
      rw [hG.eigenvalues_eq i]
      simp [v]
    have hyy : dot n y y = 1 := by
      have hn1 := hG.eigenvectorBasis.orthonormal.1 i
      rw [dot_eq_sum_repr, hrepr]
      have h2 : ‖v‖ ^ 2 = 1 := by rw [hv, hn1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [pow_two] using h2
    have hK : (2 : ℝ) ^ (n - 3) = 2 ^ n / 8 := by
      rw [show n = n - 3 + 3 by omega, pow_add]
      norm_num
    have hle := dot_mul_self_le hn a y
    rw [ha, hyy, mul_one, mul_one, hK] at hle
    exact ⟨hev ▸ dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) n (a * y), hev ▸ hle⟩
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = 4 * m := ⟨2 ^ (n - 2), by
    rw [show n = n - 2 + 2 by omega, pow_add]; norm_num; ring⟩
  have hm2 : 2 ≤ m := by
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hmR : (2 : ℝ) ^ n = 4 * m := by exact_mod_cast hm
  have key := sum_sq_le_of_four_dvd_card hm2 ev (fun v => hmult v ▸ h4 v) hone
    (by rw [hsum, hmR]) (fun i => by have := hbox i; rw [hmR] at this; constructor <;> linarith)
  rw [htr, hmR]
  nlinarith

end Tower

end CayleyDickson
