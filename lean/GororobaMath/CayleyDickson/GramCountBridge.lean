/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFrequencyBlocks
public import GororobaMath.CayleyDickson.GramInterlace
public import GororobaMath.CayleyDickson.GramEmpirical
public import GororobaMath.CayleyDickson.GramUniform
public import GororobaMath.CayleyDickson.GramPolar

/-! # Counting bridge from the sphere operand to the retained dilation

An eigenvalue count transfers along an injective map of eigenvalues whose
eigenspaces do not shrink. A Gram eigenvector at `σ ^ 2` lifts to dilation
eigenvectors at `σ` and `-σ` when `σ ≠ 0`, so twice a Gram count is at most the dilation
count over the two sign intervals. Restricting the full dilation to the
retained coordinates moves an interval count by at most the number of
deleted coordinates.
-/

@[expose] public section
noncomputable section
open MeasureTheory CayleyDickson CayleyDickson.Tower Finset Module
open scoped Matrix RealInnerProductSpace
namespace GramLimit

section Count
variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

open Classical in
/-- An injective transfer of eigenvalues whose eigenspaces do not shrink bounds the count. -/
theorem count_le_of_eigenspace {T : E →ₗ[ℝ] E} {T' : E' →ₗ[ℝ] E'} (hT : T.IsSymmetric)
    (hT' : T'.IsSymmetric) {n n' : ℕ} (hn : finrank ℝ E = n) (hn' : finrank ℝ E' = n')
    (S S' : Set ℝ) (φ : ℝ → ℝ) (inj : S.InjOn φ) (maps : ∀ μ ∈ S, φ μ ∈ S')
    (dim : ∀ μ ∈ S, finrank ℝ (Module.End.eigenspace T μ) ≤
      finrank ℝ (Module.End.eigenspace T' (φ μ))) :
    (univ.filter fun i => hT.eigenvalues hn i ∈ S).card ≤
      (univ.filter fun i => hT'.eigenvalues hn' i ∈ S').card := by
  let A := univ.filter fun i => hT.eigenvalues hn i ∈ S
  let Λ := A.image (hT.eigenvalues hn)
  have hΛ (μ : ℝ) (hμ : μ ∈ Λ) : μ ∈ S := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hμ
    exact (mem_filter.mp hi).2
  have h1 : A.card = ∑ μ ∈ Λ, (univ.filter fun i => hT.eigenvalues hn i = μ).card := by
    rw [card_eq_sum_card_image (hT.eigenvalues hn) A]
    refine sum_congr rfl fun μ hμ => congrArg card ?_
    ext i
    simp only [A, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hΛ μ hμ, h⟩⟩
  have hd : (Λ : Set ℝ).PairwiseDisjoint fun μ =>
      univ.filter fun i => hT'.eigenvalues hn' i = φ μ := by
    intro μ hμ ν hν hne
    rw [Function.onFun, disjoint_filter]
    intro i _ e1 e2
    exact hne (inj (hΛ μ hμ) (hΛ ν hν) (e1.symm.trans e2))
  calc A.card = ∑ μ ∈ Λ, (univ.filter fun i => hT.eigenvalues hn i = μ).card := h1
    _ = ∑ μ ∈ Λ, finrank ℝ (Module.End.eigenspace T μ) :=
      sum_congr rfl fun μ _ => hT.card_filter_eigenvalues_eq hn μ
    _ ≤ ∑ μ ∈ Λ, finrank ℝ (Module.End.eigenspace T' (φ μ)) :=
      sum_le_sum fun μ hμ => dim μ (hΛ μ hμ)
    _ = ∑ μ ∈ Λ, (univ.filter fun i => hT'.eigenvalues hn' i = φ μ).card :=
      (sum_congr rfl fun μ _ => hT'.card_filter_eigenvalues_eq hn' (φ μ)).symm
    _ = (Λ.biUnion fun μ => univ.filter fun i => hT'.eigenvalues hn' i = φ μ).card :=
      (card_biUnion hd).symm
    _ ≤ (univ.filter fun i => hT'.eigenvalues hn' i ∈ S').card := by
      refine card_le_card fun i hi => ?_
      obtain ⟨μ, hμ, hi⟩ := mem_biUnion.mp hi
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩
      rw [(mem_filter.mp hi).2]
      exact maps μ (hΛ μ hμ)

end Count

section Lift
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetric dilation of a square real matrix. -/
def dil (M : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 0 M Mᵀ 0

theorem dil_isSymmetric (M : Matrix ι ι ℝ) : (Matrix.toEuclideanLin (dil M)).IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [dil, Matrix.fromBlocks_transpose]

theorem gramM_isSymmetric (M : Matrix ι ι ℝ) :
    (Matrix.toEuclideanLin (Mᵀ * M)).IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_self _

/-- The lift of a Gram vector to the dilation at scale `σ`. -/
def liftLin (M : Matrix ι ι ℝ) (σ : ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun v := WithLp.toLp 2 (Sum.elim (σ⁻¹ • (M *ᵥ WithLp.ofLp v)) (WithLp.ofLp v))
  map_add' v w := by
    apply congrArg (WithLp.toLp 2)
    funext i
    cases i <;> simp [Matrix.mulVec_add]
  map_smul' c v := by
    apply congrArg (WithLp.toLp 2)
    funext i
    cases i <;> simp [Matrix.mulVec_smul, mul_left_comm]

theorem liftLin_mem (M : Matrix ι ι ℝ) {σ : ℝ} (hσ : σ ≠ 0) (v : EuclideanSpace ℝ ι)
    (hv : v ∈ Module.End.eigenspace (Matrix.toEuclideanLin (Mᵀ * M)) (σ ^ 2)) :
    liftLin M σ v ∈ Module.End.eigenspace (Matrix.toEuclideanLin (dil M)) σ := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hv' : (Mᵀ * M) *ᵥ WithLp.ofLp v = σ ^ 2 • WithLp.ofLp v := congrArg WithLp.ofLp hv
  apply congrArg (WithLp.toLp 2)
  change dil M *ᵥ Sum.elim (σ⁻¹ • (M *ᵥ WithLp.ofLp v)) (WithLp.ofLp v) =
    σ • Sum.elim (σ⁻¹ • (M *ᵥ WithLp.ofLp v)) (WithLp.ofLp v)
  have hb : Mᵀ *ᵥ (σ⁻¹ • (M *ᵥ WithLp.ofLp v)) = σ • WithLp.ofLp v := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv', smul_smul, sq, inv_mul_cancel_left₀ hσ]
  rw [dil, Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl p => simp [mul_inv_cancel_left₀ hσ]
  | inr p => simpa using congrFun hb p

/-- A Gram eigenspace at `σ ^ 2` embeds in the dilation eigenspace at `σ`. -/
theorem finrank_gram_le_dil (M : Matrix ι ι ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (Mᵀ * M)) (σ ^ 2)) ≤
      finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (dil M)) σ) := by
  let f := ((liftLin M σ).comp
      (Module.End.eigenspace (Matrix.toEuclideanLin (Mᵀ * M)) (σ ^ 2)).subtype).codRestrict
    (Module.End.eigenspace (Matrix.toEuclideanLin (dil M)) σ) (fun v => liftLin_mem M hσ v v.2)
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun v w e => ?_
  have h2 : WithLp.ofLp (v : EuclideanSpace ℝ ι) = WithLp.ofLp (w : EuclideanSpace ℝ ι) := by
    funext p
    exact congrArg (fun x : Module.End.eigenspace (Matrix.toEuclideanLin (dil M)) σ =>
      WithLp.ofLp (x : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr p)) e
  exact Subtype.ext (congrArg (WithLp.toLp 2) h2)

end Lift

section Compress
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Extension by zero along an index map. -/
def extendLin (e : α → β) : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ β :=
  Matrix.toEuclideanLin (Matrix.of fun b a => if e a = b then (1 : ℝ) else 0)

/-- Restriction along an index map. -/
def restrictLin (e : α → β) : EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α :=
  Matrix.toEuclideanLin (Matrix.of fun a b => if e a = b then (1 : ℝ) else 0)

/-- The coordinates outside the range of an index map. -/
def defectLin (e : α → β) : EuclideanSpace ℝ β →ₗ[ℝ] ({b // b ∉ Set.range e} → ℝ) :=
  LinearMap.pi fun b => LinearMap.proj b.1 ∘ₗ (WithLp.linearEquiv 2 ℝ (β → ℝ)).toLinearMap

omit [Fintype β] in
theorem extendLin_apply (e : α → β) (y : EuclideanSpace ℝ α) (b : β) :
    WithLp.ofLp (extendLin e y) b = ∑ a, if e a = b then WithLp.ofLp y a else 0 := by
  simp [extendLin, Matrix.mulVec, dotProduct]

omit [Fintype α] [DecidableEq α] in
theorem restrictLin_apply (e : α → β) (x : EuclideanSpace ℝ β) (a : α) :
    WithLp.ofLp (restrictLin e x) a = WithLp.ofLp x (e a) := by
  simp [restrictLin, Matrix.mulVec, dotProduct]

theorem inner_extend (e : α → β) (y : EuclideanSpace ℝ α) (x : EuclideanSpace ℝ β) :
    ⟪extendLin e y, x⟫ = ⟪y, restrictLin e x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, extendLin_apply, restrictLin_apply]
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

theorem restrict_extend {e : α → β} (he : Function.Injective e) (y : EuclideanSpace ℝ α) :
    restrictLin e (extendLin e y) = y := by
  ext a
  rw [restrictLin_apply, extendLin_apply]
  simp [he.eq_iff]

theorem extend_restrict {e : α → β} (he : Function.Injective e) (x : EuclideanSpace ℝ β)
    (hx : defectLin e x = 0) : extendLin e (restrictLin e x) = x := by
  ext b
  rw [extendLin_apply]
  simp only [restrictLin_apply]
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    simp [he.eq_iff]
  · have h0 : WithLp.ofLp x b = 0 := congrFun hx ⟨b, hb⟩
    have hn (a : α) : e a ≠ b := fun h => hb ⟨a, h⟩
    simp [hn, h0]

theorem restrict_matrix_extend (e : α → β) (M : Matrix β β ℝ) (y : EuclideanSpace ℝ α) :
    restrictLin e (Matrix.toEuclideanLin M (extendLin e y)) =
      Matrix.toEuclideanLin (M.submatrix e e) y := by
  have hext : WithLp.ofLp (extendLin e y) = fun b => ∑ a, if e a = b then WithLp.ofLp y a else 0 :=
    funext (extendLin_apply e y)
  ext a
  rw [restrictLin_apply, Matrix.ofLp_toLpLin, Matrix.ofLp_toLpLin, hext]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_sum,
    mul_ite, mul_zero]
  rw [sum_comm]
  simp

/-- The isometric extension by zero along an injective index map. -/
def extendIso {e : α → β} (he : Function.Injective e) :
    EuclideanSpace ℝ α →ₗᵢ[ℝ] EuclideanSpace ℝ β where
  toLinearMap := extendLin e
  norm_map' y := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_extend, restrict_extend he]

/-- Deleting coordinates moves an interval count by at most their number. -/
theorem submatrix_interval (M : Matrix β β ℝ) {e : α → β} (he : Function.Injective e)
    {N : Matrix α α ℝ} (hN : N = M.submatrix e e)
    (a : (Matrix.toEuclideanLin M).IsSymmetric) (c : (Matrix.toEuclideanLin N).IsSymmetric)
    (l u : ℝ) :
    Fintype.card {i // l < a.eigenvalues rfl i ∧ a.eigenvalues rfl i ≤ u} ≤
      Fintype.card {i // l < c.eigenvalues rfl i ∧ c.eigenvalues rfl i ≤ u} +
        (Fintype.card β - Fintype.card α) := by
  subst hN
  have hd : finrank ℝ ({b // b ∉ Set.range e} → ℝ) = Fintype.card β - Fintype.card α := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
      Set.card_range_of_injective he]
  have h := (interval_comparison a c l u (restrictLin e) (extendIso he) (defectLin e)
    (fun x hx => extend_restrict he x hx)
    (fun y => by
      change ⟪extendLin e y, Matrix.toEuclideanLin M (extendLin e y)⟫ = _
      rw [inner_extend, restrict_matrix_extend])).1
  rw [hd] at h
  exact h

end Compress

section Direction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem direction_val (u₀ : Metric.sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    (direction u₀ x : E) = ‖x‖⁻¹ • x := by
  simp [direction, directionVal, hx]

end Direction

section Scale
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eigenspace_smul (A : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (μ : ℝ) :
    Module.End.eigenspace (Matrix.toEuclideanLin (c • A)) (c * μ) =
      Module.End.eigenspace (Matrix.toEuclideanLin A) μ := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, map_smul,
    LinearMap.smul_apply, mul_smul]
  exact (smul_right_injective _ hc).eq_iff

open Classical in
/-- The matrix eigenvalues of a Hermitian matrix are a relabeling of the operator ones. -/
theorem hermitian_count {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (S : Set ℝ) :
    (univ.filter fun i => hA.eigenvalues i ∈ S).card =
      (univ.filter fun i => (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
        finrank_euclideanSpace i ∈ S).card := by
  refine Finset.card_equiv ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm) fun i => ?_
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

end Scale

theorem gram_smul {n : ℕ} (c : ℝ) (a : Tower ℝ n) : gram (c • a) = c ^ 2 • gram a := by
  change (leftMatrix (c • a))ᵀ * leftMatrix (c • a) = c ^ 2 • ((leftMatrix a)ᵀ * leftMatrix a)
  rw [High.leftMatrix_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sq]

open Classical in
theorem gramMeasure_apply {n : ℕ} (b : Tower ℝ n) {W : Set ℝ} (hW : MeasurableSet W) :
    gramMeasure b W = ENNReal.ofReal
      (((univ.filter fun i => (gram_isHermitian b).eigenvalues i ∈ W).card : ℝ) / 2 ^ n) := by
  classical
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gramMeasure b) W)]
  congr 1
  change (gramMeasure b).real W = _
  rw [← integral_indicator_one hW, gramMeasure_integral]
  simp [Set.indicator, Finset.sum_boole]

end GramLimit

namespace GramLimit.High
open GramLimit

variable {k h : ℕ}

/-- The cells of a draw labeled by the coordinates of a vector of dimension `2 ^ j`. -/
def cellEquiv {j : ℕ} (e : j = k + (h + 1)) : Cell k h ≃ Fin (2 ^ j) :=
  (idxEquiv k (h + 1)).trans ((labels (k + (h + 1))).trans (finCongr (congrArg (2 ^ ·) e.symm)))

/-- A Gaussian vector of dimension `2 ^ j` read as a draw over the index split. -/
def drawOf {j : ℕ} (e : j = k + (h + 1)) (ξ : Fin (2 ^ j) → ℝ) : Draw k h :=
  fun b u => ξ (cellEquiv e (b, u))

/-- The unit operand of a nonzero Gaussian vector is a multiple of the Gaussian operand. -/
theorem unit_eq (u₀ : Surface (Ambient (k + (h + 1)))) (ξ : Fin (2 ^ (k + (h + 1))) → ℝ)
    (hξ : (WithLp.toLp 2 ξ : Ambient (k + (h + 1))) ≠ 0) :
    unitOperand (k + (h + 1)) (direction u₀ (WithLp.toLp 2 ξ)) =
      (‖(WithLp.toLp 2 ξ : Ambient (k + (h + 1)))‖ / Real.sqrt (2 ^ (k + (h + 1))))⁻¹ •
        gaussLin k (h + 1) (drawOf rfl ξ) := by
  apply (basis ℝ (k + (h + 1))).repr.injective
  ext p
  obtain ⟨⟨b, u⟩, rfl⟩ := (idxEquiv k (h + 1)).surjective p
  change coefficient (unitOperand _ _) (idx b (h + 1) u) =
    coefficient (_ • gaussLin k (h + 1) (drawOf rfl ξ)) (idx b (h + 1) u)
  have hs : Real.sqrt (2 ^ (k + (h + 1))) ≠ 0 := by positivity
  have hy : ‖(WithLp.toLp 2 ξ : Ambient (k + (h + 1)))‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [unitOperand, operand_coeff, direction_val u₀ hξ, coefficient, map_smul, Finsupp.smul_apply,
    smul_eq_mul, ← coefficient, gaussLin_coefficient]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, inner_smul_right,
    map_one, one_mul, drawOf]
  field_simp
  rfl

open Classical in
/-- The sphere window count at one level is at most half the retained absolute window count
plus the deleted coordinates. -/
theorem level_count (u₀ : Surface (Ambient (k + (h + 1))))
    (ξ : Fin (2 ^ (k + (h + 1))) → ℝ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ : ρ < ρ') (hρ1 : ρ' ≤ 1 / 2)
    (hξ : (WithLp.toLp 2 ξ : Ambient (k + (h + 1))) ≠ 0) :
    2 * (univ.filter fun i => (gram_isHermitian (unitOperand (k + (h + 1))
        (direction u₀ (WithLp.toLp 2 ξ)))).eigenvalues i ∈
        {x : ℝ | |2 - ‖(WithLp.toLp 2 ξ : Ambient (k + (h + 1)))‖ /
          Real.sqrt (2 ^ (k + (h + 1))) * Real.sqrt x| ≤ ρ}).card ≤
      (univ.filter fun i => |2 - (|(dilationLin_isSymmetric
        (gaussLin k (h + 1) (drawOf rfl ξ))).eigenvalues rfl i|)| ≤ ρ').card +
        2 * (2 * 2 ^ (h + 1)) := by
  set R := ‖(WithLp.toLp 2 ξ : Ambient (k + (h + 1)))‖ / Real.sqrt (2 ^ (k + (h + 1)))
  set a := gaussLin k (h + 1) (drawOf rfl ξ)
  set W := {x : ℝ | |2 - R * Real.sqrt x| ≤ ρ}
  set L := leftMatrix a
  have hR : 0 < R := div_pos (norm_pos_iff.mpr hξ) (Real.sqrt_pos.mpr (by positivity))
  rw [unit_eq u₀ ξ hξ]
  have hW (x : ℝ) (hx : x ∈ W) : 2 - ρ ≤ R * Real.sqrt x ∧ R * Real.sqrt x ≤ 2 + ρ := by
    have := abs_le.mp (show |2 - R * Real.sqrt x| ≤ ρ from hx)
    constructor <;> linarith [this.1, this.2]
  have hpos (x : ℝ) (hx : x ∈ W) : 0 < x := by
    have h1 := (hW x hx).1
    have : 0 < Real.sqrt x := by
      by_contra hn
      have h0 : Real.sqrt x = 0 := le_antisymm (not_lt.mp hn) (Real.sqrt_nonneg x)
      rw [h0, mul_zero] at h1
      linarith
    exact Real.sqrt_pos.mp this
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian (R⁻¹ • a))
  have hD := dil_isSymmetric L
  have dimS (μ : ℝ) (hμ : μ ∈ W) (σ : ℝ) (hσ : σ ^ 2 = R ^ 2 * μ) (hσ0 : σ ≠ 0) :
      finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (gram (R⁻¹ • a))) μ) ≤
        finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (dil L)) σ) := by
    have e2 : μ = (R⁻¹) ^ 2 * σ ^ 2 := by
      rw [hσ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR.ne', one_pow, one_mul]
    rw [gram_smul, e2, eigenspace_smul _ (pow_ne_zero 2 (inv_ne_zero hR.ne'))]
    exact finrank_gram_le_dil L hσ0
  have inj : W.InjOn fun x => R * Real.sqrt x := by
    intro x hx y hy e
    have e' : Real.sqrt x = Real.sqrt y := mul_left_cancel₀ hR.ne' e
    exact (Real.sqrt_inj (hpos x hx).le (hpos y hy).le).mp e'
  have injN : W.InjOn fun x => -(R * Real.sqrt x) := fun x hx y hy e => inj hx hy (neg_inj.mp e)
  have sqS (μ : ℝ) (hμ : μ ∈ W) : (R * Real.sqrt μ) ^ 2 = R ^ 2 * μ := by
    rw [mul_pow, Real.sq_sqrt (hpos μ hμ).le]
  have ne0 (μ : ℝ) (hμ : μ ∈ W) : R * Real.sqrt μ ≠ 0 :=
    (mul_pos hR (Real.sqrt_pos.mpr (hpos μ hμ))).ne'
  let Ip := {t : ℝ | 2 - ρ' < t ∧ t ≤ 2 + ρ}
  let In := {t : ℝ | -2 - ρ' < t ∧ t ≤ -2 + ρ}
  have cp := count_le_of_eigenspace hT hD finrank_euclideanSpace rfl W Ip
    (fun x => R * Real.sqrt x) inj
    (fun μ hμ => ⟨by linarith [(hW μ hμ).1], (hW μ hμ).2⟩)
    (fun μ hμ => dimS μ hμ _ (sqS μ hμ) (ne0 μ hμ))
  have cn := count_le_of_eigenspace hT hD finrank_euclideanSpace rfl W In
    (fun x => -(R * Real.sqrt x)) injN
    (fun μ hμ => ⟨by linarith [(hW μ hμ).2], by linarith [(hW μ hμ).1]⟩)
    (fun μ hμ => dimS μ hμ _ (by rw [neg_sq, sqS μ hμ]) (neg_ne_zero.mpr (ne0 μ hμ)))
  have hdef : Fintype.card (BitVec (k + (h + 1)) ⊕ BitVec (k + (h + 1))) -
      Fintype.card (DilationIdx k (h + 1)) = 2 * 2 ^ (h + 1) := by
    have hc := dilation_codimension k (h + 1)
    rw [Fintype.card_sum, Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
    omega
  have emb : Function.Injective (Sum.map (retainedEmb (k := k) (h := h + 1))
      (retainedEmb (k := k) (h := h + 1))) :=
    Function.Injective.sumMap (retainedEmb_injective k (h + 1)) (retainedEmb_injective k (h + 1))
  have ip := submatrix_interval (dil L) emb (dilation_principal a) hD
    (dilationLin_isSymmetric a) (2 - ρ') (2 + ρ)
  have inn := submatrix_interval (dil L) emb (dilation_principal a) hD
    (dilationLin_isSymmetric a) (-2 - ρ') (-2 + ρ)
  rw [hdef] at ip inn
  set ev := (dilationLin_isSymmetric a).eigenvalues rfl
  have ip2 : Fintype.card {i // 2 - ρ' < hD.eigenvalues rfl i ∧ hD.eigenvalues rfl i ≤ 2 + ρ} ≤
      Fintype.card {i // 2 - ρ' < ev i ∧ ev i ≤ 2 + ρ} + 2 * 2 ^ (h + 1) := ip
  have inn2 :
      Fintype.card {i // -2 - ρ' < hD.eigenvalues rfl i ∧ hD.eigenvalues rfl i ≤ -2 + ρ} ≤
        Fintype.card {i // -2 - ρ' < ev i ∧ ev i ≤ -2 + ρ} + 2 * 2 ^ (h + 1) := inn
  have cp2 := cp.trans (le_of_eq (show _ =
      Fintype.card {i // 2 - ρ' < hD.eigenvalues rfl i ∧ hD.eigenvalues rfl i ≤ 2 + ρ} by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl))
  have cn2 := cn.trans (le_of_eq (show _ =
      Fintype.card {i // -2 - ρ' < hD.eigenvalues rfl i ∧ hD.eigenvalues rfl i ≤ -2 + ρ} by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl))
  have hsplit : Fintype.card {i // 2 - ρ' < ev i ∧ ev i ≤ 2 + ρ} +
        Fintype.card {i // -2 - ρ' < ev i ∧ ev i ≤ -2 + ρ} ≤
      (univ.filter fun i => |2 - (|ev i|)| ≤ ρ').card := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← card_union_of_disjoint]
    · refine card_le_card fun i hi => ?_
      simp only [mem_union, mem_filter, mem_univ, true_and] at hi ⊢
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp : 0 < ev i := by linarith
        rw [abs_of_pos hp]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hn : ev i < 0 := by linarith
        rw [abs_of_neg hn]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [disjoint_filter]
      intro i _ h1 h2
      linarith [h1.1, h2.2]
  change 2 * (univ.filter fun i => (gram_isHermitian (R⁻¹ • a)).eigenvalues i ∈ W).card ≤ _
  rw [hermitian_count]
  omega

open Classical in
/-- At level `j = k + (h + 1)`, the Gram spectral mass of the unit operand in the scaled window
is at most the absolute window count of the Gaussian dilation spectrum over `2 * 2 ^ j`, plus
the deleted-coordinate defect `2 / 2 ^ k`. -/
theorem level_bridge (u₀ : Surface (Ambient (k + (h + 1))))
    (ξ : Fin (2 ^ (k + (h + 1))) → ℝ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ : ρ < ρ') (hρ1 : ρ' ≤ 1 / 2) :
    gramMeasure (unitOperand (k + (h + 1)) (direction u₀ (WithLp.toLp 2 ξ)))
        {x : ℝ | |2 - ‖(WithLp.toLp 2 ξ : Ambient (k + (h + 1)))‖ /
          Real.sqrt (2 ^ (k + (h + 1))) * Real.sqrt x| ≤ ρ} ≤
      ENNReal.ofReal ((∑ i, if |2 - (|(dilationLin_isSymmetric
          (gaussLin k (h + 1) (drawOf rfl ξ))).eigenvalues rfl i|)| ≤ ρ' then (1 : ℝ) else 0) /
        (2 * 2 ^ (k + (h + 1))) + 2 / 2 ^ k) := by
  set R := ‖(WithLp.toLp 2 ξ : Ambient (k + (h + 1)))‖ / Real.sqrt (2 ^ (k + (h + 1)))
  have hWm : MeasurableSet {x : ℝ | |2 - R * Real.sqrt x| ≤ ρ} :=
    measurableSet_le (by fun_prop) measurable_const
  by_cases hξ : (WithLp.toLp 2 ξ : Ambient (k + (h + 1))) = 0
  · have hR : R = 0 := by simp only [R, hξ, norm_zero, zero_div]
    have hE : {x : ℝ | |2 - R * Real.sqrt x| ≤ ρ} = ∅ := by
      ext x
      simp only [hR, zero_mul, sub_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_le]
      rw [abs_of_pos two_pos]
      linarith
    rw [hE, measure_empty]
    exact zero_le
  rw [gramMeasure_apply _ hWm]
  apply ENNReal.ofReal_le_ofReal
  have hc := level_count u₀ ξ hρ hρρ hρ1 hξ
  rw [Finset.sum_boole]
  set c := (univ.filter fun i => (gram_isHermitian (unitOperand (k + (h + 1))
    (direction u₀ (WithLp.toLp 2 ξ)))).eigenvalues i ∈
      {x : ℝ | |2 - R * Real.sqrt x| ≤ ρ}).card
  set A := (univ.filter fun i => |2 - (|(dilationLin_isSymmetric
    (gaussLin k (h + 1) (drawOf rfl ξ))).eigenvalues rfl i|)| ≤ ρ').card
  have hcR : (2 : ℝ) * c ≤ A + 2 * (2 * 2 ^ (h + 1)) := by exact_mod_cast hc
  have hpow : (2 : ℝ) ^ (k + (h + 1)) = 2 ^ k * 2 ^ (h + 1) := pow_add _ _ _
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hh0 : (0 : ℝ) < 2 ^ (h + 1) := by positivity
  rw [hpow, div_add_div _ _ (by positivity) hk0.ne', div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hcR (le_of_lt (mul_pos hk0 (mul_pos hk0 hh0)))]

end GramLimit.High
end
