/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Eigenvalue counts from agreement of quadratic forms -/

@[expose] public section
noncomputable section
open Module LinearMap Finset
open scoped RealInnerProductSpace
namespace GramLimit

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {A B : E →ₗ[ℝ] E} {C : F →ₗ[ℝ] F}

def above (a : A.IsSymmetric) (t : ℝ) :=
  Fintype.card {i // t < a.eigenvalues rfl i}

private theorem shifted (a : A.IsSymmetric) (t : ℝ) (x : E) :
    ⟪x, A x⟫ - t * ⟪x, x⟫ =
      ∑ i, (a.eigenvalues rfl i - t) * ⟪a.eigenvectorBasis rfl i, x⟫ ^ 2 := by
  let b := a.eigenvectorBasis rfl
  rw [← b.sum_inner_mul_inner x (A x), ← b.sum_inner_mul_inner x x, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := a.eigenvectorBasis_apply_self_apply rfl x i
  simp only [OrthonormalBasis.repr_apply_apply, RCLike.ofReal_real_eq_id, id_eq] at hi
  unfold b
  rw [hi, real_inner_comm x]
  ring

private def coordinates (a : A.IsSymmetric) (p : Fin (finrank ℝ E) → Prop) :
    E →ₗ[ℝ] ({i // p i} → ℝ) :=
  LinearMap.pi fun i => innerₛₗ ℝ (a.eigenvectorBasis rfl i.val)

theorem compare_count {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (a : A.IsSymmetric) (c : C.IsSymmetric) (t : ℝ)
    (P : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G)
    (agree : ∀ x, D x = 0 →
      ⟪x, A x⟫ - t * ⟪x, x⟫ ≤ ⟪P x, C (P x)⟫ - t * ⟪P x, P x⟫) :
    above a t ≤ above c t + finrank ℝ G := by
  classical
  let p := fun i => t < a.eigenvalues rfl i
  let q := fun i => t < c.eigenvalues rfl i
  let U := coordinates a (fun i => ¬ p i)
  let V := coordinates c q
  let T := U.prod ((V.comp P).prod D)
  have ht : Function.Injective T := by
    rw [← ker_eq_bot, ker_eq_bot']
    intro x hx
    by_contra nx
    have hu : U x = 0 := congrArg Prod.fst hx
    have hv : V (P x) = 0 := congrArg (fun y => y.2.1) hx
    have hd : D x = 0 := congrArg (fun y => y.2.2) hx
    have low (i) (hi : ¬ p i) : ⟪a.eigenvectorBasis rfl i, x⟫ = 0 :=
      congrFun hu ⟨i, hi⟩
    have high (i) (hi : q i) : ⟪c.eigenvectorBasis rfl i, P x⟫ = 0 :=
      congrFun hv ⟨i, hi⟩
    have ha : 0 < ⟪x, A x⟫ - t * ⟪x, x⟫ := by
      rw [shifted a]
      apply sum_pos'
      · intro i _
        by_cases h : p i
        · exact mul_nonneg (sub_nonneg.mpr (le_of_lt h)) (sq_nonneg _)
        · rw [low i h, sq, mul_zero, mul_zero]
      · have he : ∃ i, ⟪a.eigenvectorBasis rfl i, x⟫ ≠ 0 := by
          by_contra! hz
          apply nx
          apply (a.eigenvectorBasis rfl).repr.injective
          ext i
          rw [map_zero, OrthonormalBasis.repr_apply_apply, hz]
          rfl
        obtain ⟨i, hi⟩ := he
        exact ⟨i, mem_univ _, mul_pos (sub_pos.mpr (show p i from by
          by_contra h; exact hi (low i h))) (sq_pos_of_ne_zero hi)⟩
    have hc : ⟪P x, C (P x)⟫ - t * ⟪P x, P x⟫ ≤ 0 := by
      rw [shifted c]
      apply sum_nonpos
      intro i _
      by_cases h : q i
      · rw [high i h, sq, mul_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) (sq_nonneg _)
    exact (not_lt_of_ge hc) (ha.trans_le (agree x hd))
  have h := finrank_le_finrank_of_injective ht
  rw [finrank_prod, finrank_prod, finrank_pi, finrank_pi, Fintype.card_subtype_compl,
    Fintype.card_fin] at h
  have hp := Fintype.card_subtype_le p
  rw [Fintype.card_fin] at hp
  change Fintype.card {i // p i} ≤ Fintype.card {i // q i} + finrank ℝ G
  omega

theorem rank_count (a : A.IsSymmetric) (b : B.IsSymmetric) (t : ℝ) :
    above a t ≤ above b t + finrank ℝ (A - B).range := by
  apply compare_count a b t LinearMap.id (A - B).rangeRestrict
  intro x hx
  have he : A x - B x = 0 := congrArg Subtype.val hx
  rw [sub_eq_zero.mp he]
  exact le_rfl

/-- The embedding J preserves the quadratic form and is a right inverse
of P. The defect D detects the omitted coordinates. -/
theorem compression_count {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (a : A.IsSymmetric) (c : C.IsSymmetric) (t : ℝ)
    (P : E →ₗ[ℝ] F) (J : F →ₗᵢ[ℝ] E) (D : E →ₗ[ℝ] G)
    (restore : ∀ x, D x = 0 → J (P x) = x)
    (form : ∀ y, ⟪J y, A (J y)⟫ = ⟪y, C y⟫) :
    above c t ≤ above a t ∧ above a t ≤ above c t + finrank ℝ G := by
  constructor
  · have h := compare_count c a t J.toLinearMap (0 : F →ₗ[ℝ] Fin 0 → ℝ)
      (by
        intro y _
        change _ ≤ ⟪J y, A (J y)⟫ - t * ⟪J y, J y⟫
        rw [form, J.inner_map_map])
    simpa [finrank_pi] using h
  · apply compare_count a c t P D
    intro x hx
    rw [← form, ← J.inner_map_map (P x) (P x), restore x hx]

theorem compression_interval {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (a : A.IsSymmetric) (c : C.IsSymmetric) (l u : ℝ)
    (P : E →ₗ[ℝ] F) (J : F →ₗᵢ[ℝ] E) (D : E →ₗ[ℝ] G)
    (restore : ∀ x, D x = 0 → J (P x) = x)
    (form : ∀ y, ⟪J y, A (J y)⟫ = ⟪y, C y⟫) :
    above a l - above a u ≤ above c l - above c u + finrank ℝ G := by
  have hl := (compression_count a c l P J D restore form).2
  have hu := (compression_count a c u P J D restore form).1
  omega

open MeasureTheory

def primitiveSum (a : A.IsSymmetric) (f : ℝ → ℝ) :=
  ∑ i, ∫ t in Set.Iio (a.eigenvalues rfl i), f t

theorem primitive_count (a : A.IsSymmetric) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun t => (above a t : ℝ) * f t) ∧
    primitiveSum a f = ∫ t, (above a t : ℝ) * f t := by
  let g := fun i => (Set.Iio (a.eigenvalues rfl i)).indicator f
  have hi (i) (_ : i ∈ univ) : Integrable (g i) := hf.indicator measurableSet_Iio
  have he : (fun t => (above a t : ℝ) * f t) = fun t => ∑ i, g i t := by
    funext t
    unfold above
    rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const, sum_filter]
    simp [g, Set.indicator]
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i _ => (integral_indicator measurableSet_Iio).symm

theorem primitive_rank (a : A.IsSymmetric) (b : B.IsSymmetric) {f : ℝ → ℝ}
    (hf : Integrable f) :
    |primitiveSum a f - primitiveSum b f| ≤
      (finrank ℝ (A - B).range : ℝ) * ∫ t, |f t| := by
  obtain ⟨ha, ea⟩ := primitive_count a hf
  obtain ⟨hb, eb⟩ := primitive_count b hf
  rw [ea, eb, ← integral_sub ha hb, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (ha.sub hb).norm (hf.abs.const_mul _) fun t => ?_
  change ‖(above a t : ℝ) * f t - (above b t : ℝ) * f t‖ ≤ _
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hr := rank_count b a t
  have eq : (B - A).range = (A - B).range := by rw [← neg_sub, LinearMap.range_neg]
  rw [eq] at hr
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast rank_count a b t
  · rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast hr

theorem interval_card (a : A.IsSymmetric) (l u : ℝ) :
    Fintype.card {i // l < a.eigenvalues rfl i ∧ a.eigenvalues rfl i ≤ u} =
      above a l - above a u := by
  classical
  let f := a.eigenvalues rfl
  let L := univ.filter fun i => l < f i
  let U := univ.filter fun i => u < f i
  unfold above
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  have eq : univ.filter (fun i => l < f i ∧ f i ≤ u) = L \ U := by
    ext i
    simp [L, U]
  change (univ.filter (fun i => l < f i ∧ f i ≤ u)).card = L.card - U.card
  rw [eq]
  rcases le_total l u with h|h
  · apply card_sdiff_of_subset
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i, h.trans_lt (mem_filter.mp hi).2⟩
  · have hs : L ⊆ U := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ i, h.trans_lt (mem_filter.mp hi).2⟩
    rw [sdiff_eq_empty_iff_subset.mpr hs, card_empty, Nat.sub_eq_zero_of_le (card_le_card hs)]

theorem interval_comparison {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (a : A.IsSymmetric) (c : C.IsSymmetric) (l u : ℝ)
    (P : E →ₗ[ℝ] F) (J : F →ₗᵢ[ℝ] E) (D : E →ₗ[ℝ] G)
    (restore : ∀ x, D x = 0 → J (P x) = x)
    (form : ∀ y, ⟪J y, A (J y)⟫ = ⟪y, C y⟫) :
    let m := Fintype.card {i // l < a.eigenvalues rfl i ∧ a.eigenvalues rfl i ≤ u}
    let n := Fintype.card {i // l < c.eigenvalues rfl i ∧ c.eigenvalues rfl i ≤ u}
    m ≤ n + finrank ℝ G ∧ n ≤ m + finrank ℝ G := by
  dsimp only
  rw [interval_card, interval_card]
  have hl := compression_count a c l P J D restore form
  have hu := compression_count a c u P J D restore form
  omega
end GramLimit
end
