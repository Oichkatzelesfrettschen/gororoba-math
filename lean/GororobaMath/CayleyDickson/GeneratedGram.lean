/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramPlane
public import GororobaMath.CayleyDickson.AssociatorPlane

/-!
# The generated algebra in the unit eigenspace

Biss, Christensen, Dugger and Isaksen, arXiv 0905.2987v1,
Definition 2.15 and Proposition 3.13. The product on a tower may fail
associativity. Intersecting multiplicatively closed linear spaces
containing the generators and one defines the generated algebra.

Subtracting the complex component leaves two imaginary halves. A nonzero
remainder normalizes to a quaternion axis. On the complex line the Gram
operator acts by a scalar on the entire tower.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {k : ℕ}

def pairAlgebra (a b : Tower ℝ k) : Submodule ℝ (Tower ℝ k) where
  carrier := {x | ∀ S : Submodule ℝ (Tower ℝ k), 1 ∈ S → a ∈ S → b ∈ S →
    (∀ u ∈ S, ∀ v ∈ S, u * v ∈ S) → x ∈ S}
  zero_mem' _ _ _ _ _ := Submodule.zero_mem _
  add_mem' hx hy S h1 ha hb hm := S.add_mem (hx S h1 ha hb hm) (hy S h1 ha hb hm)
  smul_mem' r _ hx S h1 ha hb hm := S.smul_mem r (hx S h1 ha hb hm)

theorem pairAlgebra_generators (a b : Tower ℝ k) :
    1 ∈ pairAlgebra a b ∧ a ∈ pairAlgebra a b ∧ b ∈ pairAlgebra a b :=
  ⟨fun _ h _ _ _ => h, fun _ _ h _ _ => h, fun _ _ _ h _ => h⟩

theorem pairAlgebra_mul {a b x y : Tower ℝ k} (hx : x ∈ pairAlgebra a b)
    (hy : y ∈ pairAlgebra a b) : x * y ∈ pairAlgebra a b :=
  fun S h1 ha hb hm => hm _ (hx S h1 ha hb hm) _ (hy S h1 ha hb hm)

theorem QuaternionPair.gram_on_image {u b a x : Tower ℝ k} (h : QuaternionPair u b)
    (ha : a ∈ LinearMap.range (embed u b)) (hx : x ∈ pairAlgebra a b) :
    gramEnd a x = dot k a a • x := by
  have h1 : (1 : Tower ℝ k) ∈ LinearMap.range (embed u b) := ⟨1, embed_one⟩
  have hs : star a ∈ LinearMap.range (embed u b) := by
    rw [star_eq_smul_one_sub]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) ha
  have hm := hx _ h1 ha second_mem (fun _ h₁ _ h₂ => h.closed h₁ h₂)
  rw [gramEnd_apply, ← h.associative hs ha hm, (mul_star_eq_dot k a).2,
    smul_mul_assoc', one_mul]

private theorem norm_positive {u : Tower ℝ k} (hu : u ≠ 0) : 0 < dot k u u :=
  lt_of_le_of_ne (dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) k u)
    (Ne.symm fun e => hu (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) e))

theorem gram_on_generated (a : Tower ℝ (k + 1)) :
    pairAlgebra a (mk (0 : Tower ℝ k) 1) ≤
      Module.End.eigenspace (gramEnd a) (dot (k + 1) a a) := by
  obtain ⟨P, Q, rfl⟩ : ∃ P Q : Tower ℝ k, a = mk P Q := ⟨_, _, rfl⟩
  let r := re k P
  let s := re k Q
  let p := P - r • 1
  let q := Q - s • 1
  have hp : re k p = 0 := by
    simp only [p, r, re_sub, re_smul, re_one, mul_one, sub_self]
  have hq : re k q = 0 := by
    simp only [q, s, re_sub, re_smul, re_one, mul_one, sub_self]
  have he : mk P Q = mk p q + cs r s := by
    simp only [p, q, cs, one_eq_mk (k := k), smul_mk, add_mk, smul_zero, add_zero,
      zero_add, sub_add_cancel]
  rw [he]
  intro x hx
  rw [Module.End.mem_eigenspace_iff]
  by_cases hz : mk p q = 0
  · rw [hz, zero_add, QuaternionPair.complex_gram]
    have e := QuaternionPair.complex_gram r s (1 : Tower ℝ (k + 1))
    rw [gramEnd_apply, mul_one, (mul_star_eq_dot _ _).2] at e
    have hn := congrArg (re (k + 1)) e
    rw [re_smul, re_smul, re_one, mul_one, mul_one] at hn
    rw [hn]
  let d := Real.sqrt (dot (k + 1) (mk p q) (mk p q))
  have hd : 0 < d := Real.sqrt_pos.mpr (norm_positive hz)
  have hu : dot (k + 1) (mk (d⁻¹ • p) (d⁻¹ • q)) (mk (d⁻¹ • p) (d⁻¹ • q)) = 1 := by
    rw [← smul_mk, dot_smul_left, dot_smul_right]
    have hs : d ^ 2 = dot (k + 1) (mk p q) (mk p q) :=
      Real.sq_sqrt (norm_positive hz).le
    rw [← hs, sq, ← mul_assoc d⁻¹ d d, inv_mul_cancel₀ hd.ne', one_mul, inv_mul_cancel₀ hd.ne']
  have h := QuaternionPair.adjoined (by rw [re_smul, hp, mul_zero])
    (by rw [re_smul, hq, mul_zero]) hu
  refine h.gram_on_image ?_ hx
  apply Submodule.add_mem
  · have hm := Submodule.smul_mem _ d
      (QuaternionPair.first_mem (a := mk (d⁻¹ • p) (d⁻¹ • q)) (b := mk (0 : Tower ℝ k) 1))
    rw [← smul_mk, smul_inv_smul₀ hd.ne'] at hm
    exact hm
  · exact Submodule.add_mem _ (Submodule.smul_mem _ r ⟨1, QuaternionPair.embed_one⟩)
      (Submodule.smul_mem _ s QuaternionPair.second_mem)

noncomputable def normalizedGram (a : Tower ℝ k) : Module.End ℝ (Tower ℝ k) :=
  (dot k a a)⁻¹ • gramEnd a

theorem normalized_zero (k : ℕ) :
    Module.End.eigenspace (normalizedGram (0 : Tower ℝ k)) 1 = ⊥ := by
  ext x
  simp [normalizedGram, dot_zero_right, eq_comm]

theorem generated_le_fixed {a : Tower ℝ (k + 1)} (ha : a ≠ 0) :
    pairAlgebra a (mk (0 : Tower ℝ k) 1) ≤ Module.End.eigenspace (normalizedGram a) 1 := by
  intro x hx
  rw [Module.End.mem_eigenspace_iff, normalizedGram, LinearMap.smul_apply,
    Module.End.mem_eigenspace_iff.mp (gram_on_generated a hx),
    inv_smul_smul₀ (norm_positive ha).ne', one_smul]

theorem normalized_has_one {a : Tower ℝ (k + 1)} (ha : a ≠ 0) :
    Module.End.HasEigenvalue (normalizedGram a) 1 :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨generated_le_fixed ha (pairAlgebra_generators _ _).2.1, ha⟩

end CayleyDickson.Tower
