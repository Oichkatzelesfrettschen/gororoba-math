/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Artin
public import GororobaMath.CayleyDickson.LeibnizShift

/-!
# Two operators on alternative levels

Composition acts from right to left. The three commutators of left and
right multiplication contribute associator coefficients −2, +1 and −2.
The historical experiment keeps only the first coefficient.
-/

@[expose] public section

namespace CayleyDickson

variable {A : Type*} [NonAssocRing A]

/-- The historical operator [L_a,L_b] − L_[a,b] in C-1800. -/
def leftCommutatorDefect (a b x : A) : A :=
  a * (b * x) - b * (a * x) - commutator a b * x

/-- The three operator commutators [L_a,L_b] + [L_a,R_b] + [R_a,R_b] in C-337. -/
def innerOperator (a b x : A) : A :=
  a * (b * x) - b * (a * x) + (a * (x * b) - a * x * b) +
    (x * b * a - x * a * b)

namespace Tower

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

theorem leftCommutatorDefect_eq (hk : k ≤ 3) (a b x : Tower R k) :
    leftCommutatorDefect a b x = (-2 : ℤ) • associator a b x := by
  rw [show (-2 : ℤ) • associator a b x = -((2 : ℤ) • associator a b x) from
    neg_smul _ _, ← associator_sub_swap_of_le_three hk]
  simp only [leftCommutatorDefect, commutator, associator, sub_mul]
  abel

theorem innerOperator_eq (hk : k ≤ 3) (a b x : Tower R k) :
    innerOperator a b x = innerDer a b x := by
  have h := leftCommutatorDefect_eq hk a b x
  have t := associator_sub_swap_of_le_three hk a b x
  have u := associator_add_swap_right_of_le_three hk a b x
  have v := associator_cyclic_of_le_three hk x b a
  have w := associator_cyclic_of_le_three hk x a b
  simp only [innerOperator, innerDer, leftCommutatorDefect, commutator, associator,
    sub_mul, mul_sub] at *
  linear_combination (norm := abel) h - t - u + v - w

theorem innerOperator_leibniz (hk : k ≤ 3) (a b x y : Tower R k) :
    innerOperator a b (x * y) = innerOperator a b x * y + x * innerOperator a b y := by
  simp only [innerOperator_eq hk, innerDer_leibniz_of_le_three hk]

/-- At x = a = e1, b = e2 and y = e4, the first product-rule summand
vanishes by alternativity. The left side is 4 e6 and the right side is −4 e6. -/
theorem leftCommutatorDefect_fails :
    ∃ a b x y : Tower ℝ 3, leftCommutatorDefect a b (x * y) ≠
      leftCommutatorDefect a b x * y + x * leftCommutatorDefect a b y := by
  refine ⟨e ℝ 3 1#3, e ℝ 3 2#3, e ℝ 3 1#3, e ℝ 3 4#3, ?_⟩
  intro h
  simp only [leftCommutatorDefect_eq (le_refl 3), e_mul_e_sign, associator_zsmul_right,
    associator_e_e_e, smul_mul_assoc, mul_smul_comm, smul_smul, BitVec.reduceXOr,
    ← add_smul] at h
  change (4 : ℤ) • e ℝ 3 6#3 = (-4 : ℤ) • e ℝ 3 6#3 at h
  exact zsmul_e_ne_zsmul_e (d := 8) (by decide) (by norm_num) 3 6#3 h

/-- The real octonion inner operator, linear in its argument. -/
noncomputable def octonionInner (a b : Tower ℝ 3) : Module.End ℝ (Tower ℝ 3) where
  toFun := innerOperator a b
  map_add' x y := by
    simp only [innerOperator, mul_add, add_mul]
    abel
  map_smul' r x := by
    simp only [innerOperator, smul_mul_assoc', mul_smul_comm', smul_sub, smul_add,
      RingHom.id_apply]

namespace InnerSpan

private abbrev I := BitVec 3
private abbrev P := {p : I // p ≠ 0}

private def axis (p : I) (t : Bool) : I :=
  if t then (if p.toNat < 4 then 4 else 2) else (if p = 1 then 2 else 1)

private def coeff (p : I) (t : Bool) (i : I) : ℤ :=
  let a := axis p t
  ccCoeff 3 a (a ^^^ p) i - 3 * basisAssocCoeff 3 a (a ^^^ p) i

/-- Seven minors, one per nonzero shift. Lean 4.35 type checking takes 24.3 ms
with asynchronous elaboration off. -/
private theorem minor : ∀ p : I, p ≠ 0 →
    coeff p false (axis p false) * coeff p true (axis p true) -
    coeff p true (axis p false) * coeff p false (axis p true) ≠ 0 := by
  decide +kernel

private noncomputable def family (q : P × Bool) : Module.End ℝ (Tower ℝ 3) :=
  let a := axis q.1.val q.2
  octonionInner (e ℝ 3 a) (e ℝ 3 (a ^^^ q.1.val))

private theorem read (p q : P) (t : Bool) (i : I) :
    (basis ℝ 3).repr (family (q, t) (e ℝ 3 i)) (p.val ^^^ i) =
      if q = p then (coeff q.val t i : ℝ) else 0 := by
  let a := axis q.val t
  change (basis ℝ 3).repr (innerOperator (e ℝ 3 a) (e ℝ 3 (a ^^^ q.val))
    (e ℝ 3 i)) _ = _
  rw [innerOperator_eq (le_refl 3), innerDer_e_e_e, ← BitVec.xor_assoc a a,
    BitVec.xor_self, BitVec.zero_xor, map_zsmul, Finsupp.smul_apply, repr_e, zsmul_eq_mul]
  simp [coeff, a, Subtype.ext_iff]

private theorem independent : LinearIndependent ℝ family := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rintro ⟨p, t⟩
  have row (i : I) :
      c (p, false) * coeff p.val false i + c (p, true) * coeff p.val true i = 0 := by
    have h := congrArg (fun D : Module.End ℝ (Tower ℝ 3) =>
      (basis ℝ 3).repr (D (e ℝ 3 i)) (p.val ^^^ i)) hc
    simpa [Fintype.sum_prod_type, Fintype.sum_bool, LinearMap.sum_apply,
      Finsupp.finsetSum_apply, read, Finset.sum_add_distrib, add_comm] using h
  have det : (coeff p.val false (axis p.val false) : ℝ) * coeff p.val true (axis p.val true) -
      coeff p.val true (axis p.val false) * coeff p.val false (axis p.val true) ≠ 0 := by
    exact_mod_cast minor p.val p.property
  apply (mul_eq_zero.mp (show _ * c (p, t) = 0 from ?_)).resolve_left det
  cases t
  · linear_combination coeff p.val true (axis p.val true) * row (axis p.val false) -
      coeff p.val true (axis p.val false) * row (axis p.val true)
  · linear_combination coeff p.val false (axis p.val false) * row (axis p.val true) -
      coeff p.val false (axis p.val true) * row (axis p.val false)

/-- The inner operators span all real octonion derivations. The two readings of
each shift separate its two chosen generators, and different shifts have disjoint matrix support. -/
theorem span_octonionInner :
    Submodule.span ℝ {D | ∃ a b, D = octonionInner a b} = leibnizSubmodule ℝ 3 := by
  have le : Submodule.span ℝ (Set.range family) ≤
      Submodule.span ℝ {D | ∃ a b, D = octonionInner a b} := by
    apply Submodule.span_mono
    rintro _ ⟨⟨p, t⟩, rfl⟩
    exact ⟨_, _, rfl⟩
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    intro x y
    have he (z : Tower ℝ 3) : octonionInner a b z = innerOperator a b z := rfl
    rw [he, he, he, innerOperator_leibniz (le_refl 3)]
  · apply le_trans _ (Submodule.finrank_mono le)
    rw [finrank_real_octonion_derivations, finrank_span_eq_card independent]
    decide

end InnerSpan
end Tower
end CayleyDickson
