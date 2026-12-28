/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AnnihilatorBound
public import GororobaMath.CayleyDickson.ScaledPairAnnihilator

/-!
# Recovering a complex line from its quaternion complement

BDI v1, Lemmas 15.3 and 15.4. The graph with first parameter zero
detects the entire quaternion complement. Orthogonal projection onto
the two imaginary axes then recovers the coefficients without choosing
a unit representative.
-/

@[expose] public section

namespace CayleyDickson.Tower

namespace ComplexAxis

open Module

variable {j : ℕ}

noncomputable abbrev I (j : ℕ) : Tower ℝ (j + 1) := mk (0 : Tower ℝ j) 1

def Perp (a x : Tower ℝ (j + 1)) : Prop :=
  dot _ x 1 = 0 ∧ dot _ x (I j) = 0 ∧ dot _ x a = 0 ∧ dot _ x (I j * a) = 0

theorem recover {a b : Tower ℝ (j + 1)} (ha : a ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0)
    (h : ∀ x, Perp a x → dot _ x b = 0) : ∃ r s : ℝ, b = cs r s * a := by
  have hn := dot_self_ne_zero (fun t : ℝ => mul_self_nonneg t) ha
  have hs : star (I j) = -I j := by
    unfold I
    rw [star_mk, neg_mk, star_zero, neg_zero]
  have hu : dot _ (I j * a) 1 = 0 := by
    rw [dot_mul_left_of_star_eq_neg hs, mul_one, hai, neg_zero]
  have hi : dot _ (I j * a) (I j) = 0 := by
    have e := iota_mul_iota_mul (j := j) (1 : Tower ℝ (j + 1))
    rw [mul_one] at e
    rw [dot_mul_left_of_star_eq_neg hs, e, dot_neg_right, ha1, neg_zero, neg_zero]
  have ho : dot _ (I j * a) a = 0 := by
    have e := dot_mul_left_of_star_eq_neg hs a a
    rw [dot_comm _ a (I j * a)] at e
    linarith
  have he : dot _ (I j * a) (I j * a) = dot _ a a := by
    rw [dot_mul_left_of_star_eq_neg hs, iota_mul_iota_mul, dot_neg_right, neg_neg]
  let r := dot _ b a / dot _ a a
  let s := dot _ b (I j * a) / dot _ a a
  let x := b - (r • a + s • (I j * a))
  have px : Perp a x := by
    unfold Perp x
    simp only [dot_sub_left, dot_add_left, dot_smul_left, ha1, hai, hb1, hbi, hu, hi,
      dot_comm _ a (I j * a), ho, he, mul_zero, add_zero, zero_add, sub_zero]
    simp [r, s, hn]
  have hx : x = 0 := by
    apply eq_zero_of_dot_self_eq_zero (fun t : ℝ => mul_self_nonneg t)
    change dot _ x (b - (r • a + s • (I j * a))) = 0
    rw [dot_sub_right, dot_add_right, dot_smul_right, dot_smul_right, h x px,
      px.2.2.1, px.2.2.2, mul_zero, mul_zero, add_zero, sub_zero]
  refine ⟨r, s, ?_⟩
  rw [cs, add_mul, smul_mul_assoc', smul_mul_assoc', one_mul]
  exact sub_eq_zero.mp hx

/-- The two perpendicular equations for b follow by a real rotation and
scaling of the equations for a. The reverse direction uses projection. -/
theorem perp_iff {a b : Tower ℝ (j + 1)} (ha : a ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0) :
    (∀ x, Perp a x → Perp b x) ↔ ∃ r s : ℝ, b = cs r s * a := by
  constructor
  · exact fun h => recover ha ha1 hai hb1 hbi fun x hx => (h x hx).2.2.1
  · rintro ⟨r, s, rfl⟩ x ⟨h1, hi, hx, hy⟩
    refine ⟨h1, hi, ?_, ?_⟩
    · rw [cs, add_mul, smul_mul_assoc', smul_mul_assoc', one_mul, dot_add_right,
        dot_smul_right, dot_smul_right, hx, hy, mul_zero, mul_zero, add_zero]
    · unfold I at *
      rw [cs, add_mul, smul_mul_assoc', smul_mul_assoc', one_mul, mul_add,
        mul_smul_comm', mul_smul_comm', iota_mul_iota_mul, dot_add_right,
        dot_smul_right, dot_smul_right, dot_neg_right, hx, hy, neg_zero, mul_zero,
        mul_zero, add_zero]

theorem isotropic_le_iff {a b : Tower ℝ (j + 1)} (hj : 1 ≤ j)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0) :
    LinearMap.ker (mulLeft ℝ (j + 2) (mk a (I j * a))) ≤
      LinearMap.ker (mulLeft ℝ (j + 2) (mk b (I j * b))) ↔
      ∃ r s : ℝ, b = cs r s * a := by
  constructor
  · intro h
    apply (perp_iff ha ha1 hai hb1 hbi).mp
    intro x hx
    let z := mk ((0 : Tower ℝ (j + 1)) + x) (I j * (0 - x))
    have hz := (isotropic_kernel_iff hj ha ha1 hai z).mpr
      ⟨0, x, mul_zero _, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, rfl⟩
    obtain ⟨u, v, _, h1, hi, hv, hw, e⟩ :=
      (isotropic_kernel_iff hj hb hb1 hbi z).mp (h (show z ∈ LinearMap.ker
        (mulLeft ℝ (j + 2) (mk a (I j * a))) from hz))
    have he : x = v := (isotropic_sum_unique e).2
    rw [he]
    exact ⟨h1, hi, hv, hw⟩
  · intro h z hz
    obtain ⟨x, y, hx, h1, hi, hy, hw, e⟩ := (isotropic_kernel_iff hj ha ha1 hai z).mp hz
    have p := (perp_iff ha ha1 hai hb1 hbi).mpr h y ⟨h1, hi, hy, hw⟩
    apply (isotropic_kernel_iff hj hb hb1 hbi z).mpr
    refine ⟨x, y, ?_, h1, hi, p.2.2.1, p.2.2.2, e⟩
    obtain ⟨r, s, rfl⟩ := h
    exact cs_mul_mul_eq_zero (fun t : ℝ => mul_self_nonneg t) hx r s

theorem reverse {a b : Tower ℝ (j + 1)} (hb : b ≠ 0)
    (h : ∃ r s : ℝ, b = cs r s * a) : ∃ r s : ℝ, a = cs r s * b := by
  obtain ⟨r, s, rfl⟩ := h
  have hn : r ^ 2 + s ^ 2 ≠ 0 := by
    intro e
    have hr : r = 0 := by nlinarith [sq_nonneg s]
    have hs : s = 0 := by nlinarith [sq_nonneg r]
    exact hb (by simp [cs, hr, hs])
  refine ⟨r / (r ^ 2 + s ^ 2), -s / (r ^ 2 + s ^ 2), ?_⟩
  simp only [cs, add_mul, smul_mul_assoc', one_mul, mul_add, mul_smul_comm',
    iota_mul_iota_mul, smul_neg, smul_smul]
  have h1 : r / (r ^ 2 + s ^ 2) * r - -s / (r ^ 2 + s ^ 2) * s = 1 := by
    field_simp
    ring
  have h2 : r / (r ^ 2 + s ^ 2) * s + -s / (r ^ 2 + s ^ 2) * r = 0 := by ring
  linear_combination (norm := module) -h1 • a - h2 • (I j * a)

theorem isotropic_eq_iff {a b : Tower ℝ (j + 1)} (hj : 1 ≤ j)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0) :
    LinearMap.ker (mulLeft ℝ (j + 2) (mk a (I j * a))) =
      LinearMap.ker (mulLeft ℝ (j + 2) (mk b (I j * b))) ↔
      ∃ r s : ℝ, b = cs r s * a := by
  rw [le_antisymm_iff, isotropic_le_iff hj ha hb ha1 hai hb1 hbi,
    isotropic_le_iff hj hb ha hb1 hbi ha1 hai]
  exact ⟨And.left, fun h => ⟨h, reverse hb h⟩⟩

theorem perp_eq_iff {a b : Tower ℝ (j + 1)}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0) :
    (∀ x, Perp a x ↔ Perp b x) ↔ ∃ r s : ℝ, b = cs r s * a := by
  constructor
  · exact fun h => (perp_iff ha ha1 hai hb1 hbi).mp fun x => (h x).mp
  · exact fun h x => ⟨(perp_iff ha ha1 hai hb1 hbi).mpr h x,
      (perp_iff hb hb1 hbi ha1 hai).mpr (reverse hb h) x⟩

theorem negative_eq_iff {a b : Tower ℝ (j + 1)} (hj : 1 ≤ j)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0) :
    LinearMap.ker (mulLeft ℝ (j + 2) (mk a (-(I j * a)))) =
      LinearMap.ker (mulLeft ℝ (j + 2) (mk b (-(I j * b)))) ↔
      ∃ r s : ℝ, b = cs r s * a := by
  rw [← isotropic_eq_iff hj ha hb ha1 hai hb1 hbi, SetLike.ext_iff, SetLike.ext_iff]
  simp only [LinearMap.mem_ker, mulLeft_apply, I,
    isotropic_kernel_neg_iff hj ha ha1 hai, isotropic_kernel_neg_iff hj hb hb1 hbi,
    isotropic_kernel_iff hj ha ha1 hai, isotropic_kernel_iff hj hb hb1 hbi]
  refine ⟨?_, fun h z => h (reflect z)⟩
  intro h z
  have e := h (reflect z)
  exact Eq.mp (congrArg (fun w => IsotropicSum a w ↔ IsotropicSum b w)
    (reflect_reflect (A := Tower ℝ (j + 1)) z)) e

/-- The plane generated by the distinguished complex axis and a. -/
noncomputable def plane (a : Tower ℝ (j + 1)) :=
  Submodule.span ℝ ({1, I j, a, I j * a} : Set (Tower ℝ (j + 1)))

theorem plane_le {a b : Tower ℝ (j + 1)} (h : ∃ r s : ℝ, b = cs r s * a) :
    plane b ≤ plane a := by
  obtain ⟨r, s, rfl⟩ := h
  have h1 : (1 : Tower ℝ (j + 1)) ∈ plane a := Submodule.subset_span (by simp)
  have hi : I j ∈ plane a := Submodule.subset_span (by simp)
  have ha : a ∈ plane a := Submodule.subset_span (by simp)
  have hu : I j * a ∈ plane a := Submodule.subset_span (by simp)
  apply Submodule.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact h1
  · exact hi
  · rw [cs, add_mul, smul_mul_assoc', smul_mul_assoc', one_mul]
    exact (plane a).add_mem ((plane a).smul_mem r ha) ((plane a).smul_mem s hu)
  · unfold I
    rw [cs, add_mul, smul_mul_assoc', smul_mul_assoc', one_mul, mul_add,
      mul_smul_comm', mul_smul_comm', iota_mul_iota_mul]
    exact (plane a).add_mem ((plane a).smul_mem r hu)
      ((plane a).smul_mem s ((plane a).neg_mem ha))

theorem plane_eq_iff {a b : Tower ℝ (j + 1)}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0) :
    plane a = plane b ↔ ∃ r s : ℝ, b = cs r s * a := by
  constructor
  · intro he
    apply recover ha ha1 hai hb1 hbi
    intro x hx
    let f : Tower ℝ (j + 1) →ₗ[ℝ] ℝ :=
      { toFun := fun y => dot _ x y
        map_add' := fun y z => dot_add_right _ x y z
        map_smul' := fun r y => by rw [dot_smul_right]; rfl }
    have hs : plane a ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hx.1
      · exact hx.2.1
      · exact hx.2.2.1
      · exact hx.2.2.2
    rw [he] at hs
    exact hs (show b ∈ plane b from Submodule.subset_span (by simp))
  · exact fun h => le_antisymm (plane_le (reverse hb h)) (plane_le h)

end ComplexAxis
end CayleyDickson.Tower
