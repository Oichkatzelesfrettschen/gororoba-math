/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SedenionRigidity
public import GororobaMath.CayleyDickson.GramSecondProjection

/-!
# Maximal annihilators at level five and above

Normalize the product of the two frame vectors by their common squared
length. Each nonzero annihilator vector has the opposite direction.
This supplies the orthogonality hypothesis of GramSecondProjection
at level five and discharges the base case of BDI Proposition 15.6.
-/

@[expose] public section

namespace CayleyDickson.Tower.ComplexAxis

private theorem squares (t : ℝ) : 0 ≤ t * t := mul_self_nonneg t

private noncomputable def axis (a b : Tower ℝ 3) : Tower ℝ 3 :=
  (dot 3 a a)⁻¹ • (a * b)

private theorem axis_unit {a b : Tower ℝ 3} (hn : dot 3 a a = dot 3 b b)
    (hp : dot 3 a a ≠ 0) : dot 3 (axis a b) (axis a b) = 1 := by
  rw [axis, dot_smul_left, dot_smul_right, dot_mul_self_of_le_three (le_refl 3), ← hn]
  field_simp

private theorem kernel_graph {a b x y : Tower ℝ 3} (ha : re 3 a = 0) (hb : re 3 b = 0)
    (hab : dot 3 a b = 0) (hn : dot 3 a a = dot 3 b b) (hp : dot 3 a a ≠ 0)
    (h : mk a b * mk x y = 0) : y = -(axis a b * x) := by
  change mk x y ∈ LinearMap.ker (mulLeft ℝ 4 (mk a b)) at h
  rw [ker_mulLeft_mk_eq_range_kvecMap (by norm_num) ha hb hab rfl hn.symm hp] at h
  obtain ⟨t, ht⟩ := h
  rw [kvecMap_apply, kvec, mk_inj] at ht
  obtain ⟨rfl, rfl⟩ := ht
  let u := associator a b t
  have hbu : re 3 (b * u) = 0 := by
    rw [re_mul_of_re_eq_zero_left hb, dot_comm, dot_associator_mid, neg_zero]
  have hba : b * a = -(a * b) :=
    mul_comm_neg_of_dot_eq_zero hb ha (by rw [dot_comm]; exact hab)
  have he : dot 3 (b * u) a = 0 := by
    rw [(dot_mul_adjoint 3 b u a).1, star_eq_neg_of_re_eq_zero hb, neg_mul,
      hba, neg_neg, dot_associator_mul]
  have e := mul_mul_eq_neg_mul_mul ha hb (re_associator a b t) hab
    (dot_associator_left a b t) (dot_associator_mid a b t) (dot_associator_mul a b t)
  rw [mul_comm_neg_of_dot_eq_zero hbu ha he, e, neg_neg, axis, smul_mul_assoc',
    mul_smul_comm', smul_smul, inv_mul_cancel₀ hp, one_smul]

private theorem axis_flip {a b x y : Tower ℝ 3} (ha : mk a b ≠ 0) (hx : mk x y ≠ 0)
    (h : mk a b * mk x y = 0) : axis x y = -axis a b := by
  obtain ⟨ra,rb,hab,hn,hp⟩ := criterion_of_mk_mul_mk_eq_zero squares ha hx h
  obtain ⟨rx,ry,hxy,_,hq⟩ :=
    criterion_of_mk_mul_mk_eq_zero squares hx ha (mul_eq_zero_rev squares h)
  have e := mul_comm_neg_of_dot_eq_zero rx ry hxy
  have f := kernel_graph ra rb hab hn hp h
  unfold axis at f
  rw [axis, e, f, neg_mul, neg_neg, right_alternative_of_le_three (le_refl 3),
    mul_self_eq_neg_smul_of_re_eq_zero rx, mul_neg, mul_smul_comm', mul_one, smul_neg,
    smul_smul, inv_mul_cancel₀ hq, one_smul]
  rfl

/-- The two end vectors of a chain of three zero products are
orthogonal. The middle edge reverses the normalized octonion direction,
so the two terms of the inner product cancel. -/
theorem chain_orthogonal {w a b z : Tower ℝ 4} (hw : w ≠ 0) (ha : a ≠ 0)
    (hwa : w * a = 0) (hwb : w * b = 0) (haz : a * z = 0) : dot 4 b z = 0 := by
  obtain ⟨p,q,rfl⟩ : ∃ p q : Tower ℝ 3, w = mk p q := ⟨_, _, rfl⟩
  obtain ⟨u,v,rfl⟩ : ∃ u v : Tower ℝ 3, a = mk u v := ⟨_, _, rfl⟩
  obtain ⟨c,d,rfl⟩ : ∃ c d : Tower ℝ 3, b = mk c d := ⟨_, _, rfl⟩
  obtain ⟨x,y,rfl⟩ : ∃ x y : Tower ℝ 3, z = mk x y := ⟨_, _, rfl⟩
  obtain ⟨rp,rq,hpq,hn,hp⟩ := criterion_of_mk_mul_mk_eq_zero squares hw ha hwa
  obtain ⟨ru,rv,huv,hm,hu⟩ :=
    criterion_of_mk_mul_mk_eq_zero squares ha hw (mul_eq_zero_rev squares hwa)
  rw [dot_mk, kernel_graph rp rq hpq hn hp hwb, kernel_graph ru rv huv hm hu haz,
    axis_flip hw ha hwa, neg_mul, neg_neg, dot_neg_left,
    dot_mul_mul_left_of_le_three (le_refl 3), axis_unit hn hp, one_mul, add_neg_cancel]

open Module

/-- The two four-dimensional kernels coincide. A two-dimensional intersection
would require two orthogonal imaginary subspaces of dimensions at least
fourteen and two. -/
theorem common_four {a b : Tower ℝ 4} (h : Maximal (mk a b)) : ann a = ann b := by
  obtain ⟨ha,_,loss⟩ := Maximal.split (j := 3) h (by decide)
  have da : finrank ℝ (ann a) = 4 := by
    have H : finrank ℝ (ann a) + 16 = 20 := ha.2
    omega
  have dx : GramExtremum.MaxKernel 1 (mk a b) := by
    have H : finrank ℝ (ann (mk a b)) + 20 = 36 := h.2
    change finrank ℝ (ann (mk a b)) + 16 = 32
    omega
  let S : Submodule ℝ (Tower ℝ 4) := ann a ⊓ ann b
  change finrank ℝ (ann a) ≤ finrank ℝ S + 2 at loss
  have hn : 0 < finrank ℝ S := by omega
  have := Module.nontrivial_of_finrank_pos hn
  obtain ⟨w,hw⟩ := exists_ne (0 : S)
  have hw' : w.val ≠ 0 := fun e => hw (Subtype.ext e)
  apply GramExtremum.equal_kernels (n := 0) h.1 dx
  intro z hz
  rw [dot_comm]
  exact chain_orthogonal hw' ha.1
    (mul_eq_zero_rev squares (show a * w.val = 0 from w.2.1))
    (mul_eq_zero_rev squares (show b * w.val = 0 from w.2.2)) hz

/-- The maximal case of BDI Theorem 14.6 at level five. -/
theorem classified_three : Classified 3 := by
  intro x hx
  obtain ⟨a,b,rfl⟩ : ∃ a b : Tower ℝ 4, x = mk a b := ⟨_, _, rfl⟩
  obtain ⟨ha,hb,-⟩ := Maximal.split (j := 3) hx (by decide)
  obtain ⟨ha1,hai⟩ := ha.pure (j := 3) (by decide)
  have prop := rigid_four a b ha hb (common_four hx).le
  rcases maximal_proportional (j := 3) (by decide) ha.1 ha1 hai prop hx.2 with e | e
  · exact ⟨a, true, ha, by rw [e]; rfl⟩
  · exact ⟨a, false, ha, by rw [e]; rfl⟩

/-- Every nonzero maximizer from level five on is a signed double of
a nonzero maximizer one level below. -/
theorem maximal_descent {j : ℕ} (hj : 3 ≤ j) : Classified j ∧ Rigid j :=
  descent classified_three hj

/-- The two signed branches exhaust the nonzero maximizers, without
a unit norm assumption. Both signs attain the bound by BDI 10.2. -/
theorem maximal_iff_branch {j : ℕ} (hj : 3 ≤ j) (x : Tower ℝ (j + 2)) :
    Maximal x ↔ ∃ (a : Tower ℝ (j + 1)) (s : Bool), Maximal a ∧ x = branch s a := by
  refine ⟨(maximal_descent hj).1 x, ?_⟩
  rintro ⟨a,s,ha,rfl⟩
  obtain ⟨h1,hi⟩ := ha.pure hj
  refine ⟨fun e => ha.1 (congrArg (reHalf ℝ (j + 1)) e), ?_⟩
  have hd : finrank ℝ (ann (branch s a)) = 2 ^ (j + 1) - 4 + finrank ℝ (ann a) := by
    cases s
    · exact finrank_ker_isotropic_neg (by omega) ha.1 h1 hi
    · exact finrank_ker_isotropic (by omega) ha.1 h1 hi
  have he := ha.2
  rw [pow_succ 2 (j + 1)]
  omega

end CayleyDickson.Tower.ComplexAxis
