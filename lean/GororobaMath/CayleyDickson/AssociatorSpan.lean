/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.HistoricalOperators

/-!
# The full associator span on real octonions

Bilinearity reduces the two inputs to basis units. The scalar axis
vanishes and reversing an unordered pair changes the sign.
-/

@[expose] public section

namespace CayleyDickson.Tower.Historical

abbrev O := Tower ℝ 3

noncomputable def defectAt (k : ℕ) :
    Tower ℝ k →ₗ[ℝ] Tower ℝ k →ₗ[ℝ] Module.End ℝ (Tower ℝ k) := by
  refine LinearMap.mk₂ ℝ (fun a b => (show Module.End ℝ (Tower ℝ k) from
    { toFun := leftCommutatorDefect a b
      map_add' := by
        intro x y
        simp only [leftCommutatorDefect, mul_add]
        abel
      map_smul' := by
        intro r x
        simp only [leftCommutatorDefect, mul_smul_comm', smul_sub, RingHom.id_apply] }))
    ?_ ?_ ?_ ?_
  all_goals
    intros
    apply LinearMap.ext
    intro x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
      leftCommutatorDefect, commutator, mul_add, add_mul, smul_mul_assoc', mul_smul_comm',
      smul_sub, sub_mul]
  all_goals abel

noncomputable abbrev defect := defectAt 3

private theorem defect_basis (i j : I) :
    defect (e ℝ 3 i) (e ℝ 3 j) ∈ Submodule.span ℝ (Set.range old) := by
  by_cases hi : i = 0
  · subst i
    rw [show defect (e ℝ 3 0) (e ℝ 3 j) = 0 by
      apply LinearMap.ext
      intro x
      change leftCommutatorDefect (e ℝ 3 0) (e ℝ 3 j) x = 0
      simp [leftCommutatorDefect, commutator]]
    exact Submodule.zero_mem _
  by_cases hj : j = 0
  · subst j
    rw [show defect (e ℝ 3 i) (e ℝ 3 0) = 0 by
      apply LinearMap.ext
      intro x
      change leftCommutatorDefect (e ℝ 3 i) (e ℝ 3 0) x = 0
      simp [leftCommutatorDefect, commutator]]
    exact Submodule.zero_mem _
  have tri : ∀ i j : I, i < j ∨ i = j ∨ j < i := by decide
  rcases tri i j with h | h | h
  · exact Submodule.subset_span ⟨⟨(i, j), hi, h⟩, rfl⟩
  · subst j
    rw [show defect (e ℝ 3 i) (e ℝ 3 i) = 0 by
      apply LinearMap.ext
      intro x
      change leftCommutatorDefect (e ℝ 3 i) (e ℝ 3 i) x = 0
      simp [leftCommutatorDefect, commutator]]
    exact Submodule.zero_mem _
  · let q : Pair := ⟨(j, i), hj, h⟩
    rw [show defect (e ℝ 3 i) (e ℝ 3 j) = -old q by
      apply LinearMap.ext
      intro x
      change leftCommutatorDefect (e ℝ 3 i) (e ℝ 3 j) x =
        -leftCommutatorDefect (e ℝ 3 j) (e ℝ 3 i) x
      simp only [leftCommutatorDefect, commutator, sub_mul]
      abel]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨q, rfl⟩)

theorem span_defect :
    Submodule.span ℝ (Set.range fun ab : O × O => defect ab.1 ab.2) =
      Submodule.span ℝ (Set.range old) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change defect a b ∈ _
    rw [← (basis ℝ 3).sum_repr a, ← (basis ℝ 3).sum_repr b, map_sum defect,
      LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, LinearMap.smul_apply, map_sum]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    rw [map_smul, basis_apply, basis_apply]
    exact Submodule.smul_mem _ _ (defect_basis i j)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, rfl⟩
    exact Submodule.subset_span ⟨(e ℝ 3 q.val.1, e ℝ 3 q.val.2), rfl⟩

theorem finrank_defect :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun ab : O × O => defect ab.1 ab.2)) = 21 := by
  rw [span_defect, finrank_old]

/-- The alternating associator uses the negative of the historical operator. -/
noncomputable def alternatingAt (k : ℕ) (a b : Tower ℝ k) : Module.End ℝ (Tower ℝ k) :=
  -defectAt k a b

noncomputable abbrev alternating := alternatingAt 3

theorem alternating_apply {k : ℕ} (a b x : Tower ℝ k) :
    alternatingAt k a b x = associator a b x - associator b a x := by
  change -leftCommutatorDefect a b x = _
  simp only [leftCommutatorDefect, commutator, associator, sub_mul]
  abel

theorem finrank_alternating :
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun ab : O × O => alternating ab.1 ab.2)) = 21 := by
  have h : Submodule.span ℝ (Set.range fun ab : O × O => alternating ab.1 ab.2) =
      Submodule.span ℝ (Set.range fun ab : O × O => defect ab.1 ab.2) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨q, rfl⟩
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨q, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨q, rfl⟩
      have hm : alternating q.1 q.2 ∈ Submodule.span ℝ
          (Set.range fun ab : O × O => alternating ab.1 ab.2) :=
        Submodule.subset_span ⟨q, rfl⟩
      have hn := Submodule.neg_mem _ hm
      simp only [alternating, alternatingAt, neg_neg] at hn
      exact hn
  rw [h, finrank_defect]

theorem alternating_fails (q : Pair) :
    alternating (e ℝ 3 q.val.1) (e ℝ 3 q.val.2) ∉ leibnizSubmodule ℝ 3 := by
  change -old q ∉ leibnizSubmodule ℝ 3
  simpa using fails q

theorem finrank_alternating_of_le_two {k : ℕ} (hk : k ≤ 2) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun ab : Tower ℝ k × Tower ℝ k => alternatingAt k ab.1 ab.2)) = 0 := by
  have h : Submodule.span ℝ
      (Set.range fun ab : Tower ℝ k × Tower ℝ k => alternatingAt k ab.1 ab.2) = ⊥ := by
    apply eq_bot_iff.mpr
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, rfl⟩
    change alternatingAt k q.1 q.2 = 0
    apply LinearMap.ext
    intro x
    change alternatingAt k q.1 q.2 x = 0
    rw [alternating_apply, associator_eq_zero_of_le_two hk, associator_eq_zero_of_le_two hk,
      sub_self]
  rw [h, finrank_bot]

end CayleyDickson.Tower.Historical
