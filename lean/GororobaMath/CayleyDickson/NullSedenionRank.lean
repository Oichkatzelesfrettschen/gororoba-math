/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SedenionKernelGenerators
public import GororobaMath.CayleyDickson.LevelFiveNecessaryConditions
public import GororobaMath.CayleyDickson.SedenionNullityBound

/-!
# The kernel generators of a generic null sedenion are independent

Convention: `Tower K 4` is the sedenion level of `GororobaMath.CayleyDickson.Tower` over a field
`K` whose star is the identity, `x = mk a b` with octonions `a` and `b`, `a' = a - re a` and
`b' = b - re b` their imaginary parts, and `w = a' b' - re (a' b')`. The generic row of the table of
row A5-794 of gororoba-quantum, carried to every field of characteristic other than 2 by row A5-798,
is the case where `a'`, `b'` and `w` are linearly independent. Then the four kernel generators of
`GororobaMath.CayleyDickson.SedenionKernelGenerators`,

    x* = (a*, -b),  x* h = (b, a*),  x* (a, 0) = (N(a), -b a*),  x* (b, 0) = (a* b, -N(b)),

are linearly independent: the imaginary parts of `a* b` and of `b a*` carry `w` with the
coefficients `-1` and `1`, so the first halves give the coefficients of `x*`, `x* h` and
`x* (b, 0)` and the second halves that of `x* (a, 0)`. For a null `x` this gives the nullity at
least `4`. The upper bound `4` of the generic row and the row of nullity 6 are not proved here;
`GororobaMath.CayleyDickson.SedenionNullityBound` holds the rows of nullity 8 and 10 at the elements
`(p, ±ι p)` and the bound 10.

## Main results

* `Tower.kernel_generators_linearIndependent`: the four generators are independent.
* `Tower.four_le_finrank_ker_mulLeft_of_generic`: the nullity of a generic null sedenion is at
  least `4`.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K]

theorem kernel_generators_linearIndependent (a b : Tower K 3)
    (hind : LinearIndependent K ![a - re 3 a • 1, b - re 3 b • 1,
      (a - re 3 a • 1) * (b - re 3 b • 1) - re 3 ((a - re 3 a • 1) * (b - re 3 b • 1)) • 1]) :
    LinearIndependent K ![star (mk a b), star (mk a b) * mk 0 1, star (mk a b) * mk a 0,
      star (mk a b) * mk b 0] := by
  set α := re 3 a with hα
  set β := re 3 b with hβ
  set a' := a - α • (1 : Tower K 3) with ha'
  set b' := b - β • (1 : Tower K 3) with hb'
  set r := re 3 (a' * b') with hr
  set w := a' * b' - r • (1 : Tower K 3) with hw
  have ha : a = α • 1 + a' := by rw [ha']; abel
  have hb : b = β • 1 + b' := by rw [hb']; abel
  have hsa' : star a' = -a' := star_sub_re_smul_one a
  have hsb' : star b' = -b' := star_sub_re_smul_one b
  have hsw : star w = -w := star_sub_re_smul_one (a' * b')
  have hsa : star a = α • 1 - a' := by
    rw [ha, star_add, star_smul', star_one, hsa', sub_eq_add_neg]
  have hab : a' * b' = r • 1 + w := by rw [hw]; abel
  have hba : b' * a' = r • 1 - w := by
    have h := congrArg star hab
    rw [star_mul, hsa', hsb', neg_mul_neg, star_add, star_smul', star_one, hsw] at h
    rw [h, sub_eq_add_neg]
  have hre : ∀ c₀ c₁ c₂ c₃ : K, c₀ • (1 : Tower K 3) + (c₁ • a' + c₂ • b' + c₃ • w) = 0 →
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
    intro c₀ c₁ c₂ c₃ h
    have h0 := congrArg (re 3) h
    rw [re_add, re_smul, re_one, re_add, re_add, re_smul, re_smul, re_smul, re_sub_re_smul_one a,
      re_sub_re_smul_one b, re_sub_re_smul_one (a' * b'), re_zero] at h0
    have hc0 : c₀ = 0 := by simpa using h0
    rw [hc0, zero_smul, zero_add] at h
    have := Fintype.linearIndependent_iff.1 hind ![c₁, c₂, c₃]
      (by simpa [Fin.sum_univ_three] using h)
    exact ⟨this 0, this 1, this 2⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • star (mk a b) + g 1 • (star (mk a b) * mk 0 1) + g 2 • (star (mk a b) * mk a 0) +
      g 3 • (star (mk a b) * mk b 0) = 0 := by simpa [Fin.sum_univ_four] using hg
  rw [star_mk, mk_mul_mk, mk_mul_mk, mk_mul_mk, smul_mk, smul_mk, smul_mk, smul_mk, mk_add_mk,
    mk_add_mk, mk_add_mk, zero_eq_mk 3, mk_inj] at hg'
  obtain ⟨E1, E2⟩ := hg'
  simp only [mul_zero, star_one, star_zero, one_mul, zero_mul, zero_add, neg_mul,
    mul_neg, neg_neg, zero_sub, add_zero] at E1 E2
  rw [(mul_star_eq_dot 3 a).2] at E1
  rw [(mul_star_eq_dot 3 b).1] at E2
  rw [hsa] at E1 E2
  rw [hb] at E1 E2
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc', mul_smul_comm', one_mul,
    mul_one] at E1 E2
  rw [hab] at E1
  rw [hba] at E2
  obtain ⟨h1, h2, h3⟩ := hre (g 0 * α + g 1 * β + g 2 * dot 3 a a + g 3 * (α * β - r))
    (-g 0 - g 3 * β) (g 1 + g 3 * α) (-g 3) (by linear_combination (norm := module) E1)
  obtain ⟨k1, k2, k3⟩ := hre
    (-g 0 * β + g 1 * α - g 2 * (α * β - r) - g 3 * dot 3 (β • 1 + b') (β • 1 + b'))
    (-g 1 + g 2 * β) (-g 0 - g 2 * α) (-g 2) (by linear_combination (norm := module) E2)
  have e2 : g 2 = 0 := neg_eq_zero.1 k3
  have e3 : g 3 = 0 := neg_eq_zero.1 h3
  have e0 : g 0 = 0 := by linear_combination -h1 - β * e3
  have e1 : g 1 = 0 := by linear_combination h2 - α * e3
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-- A null sedenion in the generic row of the table has nullity at least `4`. -/
theorem four_le_finrank_ker_mulLeft_of_generic {a b : Tower K 3} (hN : dot 4 (mk a b) (mk a b) = 0)
    (hind : LinearIndependent K ![a - re 3 a • 1, b - re 3 b • 1,
      (a - re 3 a • 1) * (b - re 3 b • 1) - re 3 ((a - re 3 a • 1) * (b - re 3 b • 1)) • 1]) :
    4 ≤ finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) := by
  obtain ⟨g1, g2, g3, g4⟩ := kernel_generators_of_dot_self_eq_zero hN
  have hmem : ∀ i, ![star (mk a b), star (mk a b) * mk 0 1, star (mk a b) * mk a 0,
      star (mk a b) * mk b 0] i ∈ LinearMap.ker (mulLeft K 4 (mk a b)) := by
    intro i
    rw [LinearMap.mem_ker]
    fin_cases i
    · exact g1
    · exact g2
    · exact g3
    · exact g4
  have hli := kernel_generators_linearIndependent a b hind
  have hli' : LinearIndependent K (fun i => (⟨_, hmem i⟩ : LinearMap.ker (mulLeft K 4 (mk a b)))) :=
    LinearIndependent.of_comp (LinearMap.ker (mulLeft K 4 (mk a b))).subtype hli
  have h4 := hli'.fintype_card_le_finrank
  rwa [Fintype.card_fin] at h4

end Tower

end CayleyDickson
