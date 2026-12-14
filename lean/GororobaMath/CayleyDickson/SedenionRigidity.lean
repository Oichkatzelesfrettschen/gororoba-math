/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.MaximalDescent
public import GororobaMath.CayleyDickson.SedenionCriterion

/-!
# Rigidity of a sedenion annihilator

First project onto the two frame vectors. The associator range detects
the residual orthogonal to the quaternion subalgebra. A complex rotation
then detects both coefficients along the product of the frame vectors.
-/

@[expose] public section

namespace CayleyDickson.Tower.ComplexAxis

private theorem rotate {a b : Tower ℝ 3} (ha : re 3 a = 0) (hb : re 3 b = 0)
    (r s : ℝ) : cs r s * mk a b = mk (r • a + s • b) (r • b + s • (-a)) := by
  rw [cs, add_mul, smul_mul_assoc', smul_mul_assoc', one_mul, mk_mul_mk,
    star_eq_neg_of_re_eq_zero ha, star_eq_neg_of_re_eq_zero hb,
    zero_mul, mul_one, mul_zero, one_mul, zero_sub, neg_neg, zero_add,
    smul_mk, smul_mk, mk_add_mk]

private theorem frame {a b : Tower ℝ 3} (h : Maximal (mk a b)) :
    re 3 a = 0 ∧ re 3 b = 0 ∧ dot 3 a b = 0 ∧ dot 3 a a = dot 3 b b ∧ dot 3 a a ≠ 0 := by
  have hn : 0 < Module.finrank ℝ (ann (mk a b)) := by have := h.2; norm_num at *; omega
  have := Module.nontrivial_of_finrank_pos hn
  obtain ⟨⟨⟨c,d⟩, hy⟩, he⟩ := exists_ne (0 : ann (mk a b))
  exact criterion_of_mk_mul_mk_eq_zero (fun t : ℝ => mul_self_nonneg t) h.1
    (a := a) (b := b) (c := c) (d := d) (fun e => he (Subtype.ext e)) hy

set_option maxHeartbeats 800000 in
-- Comparing two concrete level-four kernel ranges exceeds the default reduction budget.
private theorem residual {a b u v : Tower ℝ 3} (h : Maximal (mk a b))
    (inc : ann (mk a b) ≤ ann (mk u v)) (hu : u ∈ hperp a b) : mk u v = 0 := by
  by_contra hz
  have hm : Maximal (mk u v) := by
    have hl := Submodule.finrank_mono inc
    have he := h.2
    have H : Module.finrank ℝ (ann (mk u v)) = 0 ∨ Module.finrank ℝ (ann (mk u v)) = 4 :=
      finrank_ker_mulLeft_mk_eq_zero_or_four (fun t : ℝ => mul_self_nonneg t) hz
    refine ⟨hz, ?_⟩
    norm_num at he ⊢
    omega
  obtain ⟨ha,hb,hab,hn,hp⟩ := frame h
  obtain ⟨hu',hv,huv,he,hq⟩ := frame hm
  rw [← range_assocMap_eq_hperp (by norm_num) ha hb hab rfl hn.symm hp] at hu
  obtain ⟨y, hy⟩ := hu
  rw [assocMap_apply] at hy
  have hm' : kvec a b (dot 3 a a) y ∈ ann (mk u v) :=
    by
    apply inc
    change mk a b * kvec a b (dot 3 a a) y = 0
    exact mk_mul_kvec ha hb hab rfl hn.symm y
  change kvec a b (dot 3 a a) y ∈ LinearMap.ker (mulLeft ℝ 4 (mk u v)) at hm'
  rw [ker_mulLeft_mk_eq_range_kvecMap (by norm_num) hu' hv huv rfl he.symm hq] at hm'
  obtain ⟨z, hz'⟩ := hm'
  rw [kvecMap_apply, kvec, kvec, hy] at hz'
  have e := congrArg (fun x => dot 3 x u) (mk_inj.mp hz').1
  rw [dot_smul_left, dot_associator_left, mul_zero, dot_smul_left] at e
  exact mul_ne_zero hp hq e.symm

private theorem projectFrame {a b u v : Tower ℝ 3} (h : Maximal (mk a b))
    (inc : ann (mk a b) ≤ ann (mk u v)) (hu : re 3 u = 0)
    (hc : dot 3 u (a * b) = 0) : ∃ r s : ℝ, mk u v = cs r s * mk a b := by
  obtain ⟨ha,hb,hab,hn,hp⟩ := frame h
  let r := dot 3 u a / dot 3 a a
  let s := dot 3 u b / dot 3 a a
  refine ⟨r, s, sub_eq_zero.mp ?_⟩
  have H : ann (mk a b) ≤ ann (mk u v - cs r s * mk a b) := by
    intro z hz
    change (mk u v - cs r s * mk a b) * z = 0
    have e : mk u v * z = 0 := inc hz
    rw [sub_mul, e, cs_mul_mul_eq_zero (fun t : ℝ => mul_self_nonneg t)
      (show mk a b * z = 0 from hz), sub_zero]
  rw [rotate ha hb, mk_sub_mk] at H ⊢
  apply residual h H
  have hax : dot 3 a (a * b) = 0 := dot_hbasis ha hb hab rfl hn.symm 1 3
  have hbx : dot 3 b (a * b) = 0 := dot_hbasis ha hb hab rfl hn.symm 2 3
  rw [mem_hperp]
  intro i
  fin_cases i
  · change dot 3 _ 1 = 0
    rw [dot_sub_left, dot_add_left, dot_smul_left, dot_smul_left, dot_one_right,
      dot_one_right, dot_one_right, hu, ha, hb, mul_zero, mul_zero, add_zero, sub_zero]
  all_goals simp [hbasis, dot_sub_left, dot_add_left, dot_smul_left, hab, dot_comm 3 b a,
    hc, hax, hbx, ← hn, r, s, hp]

/-- A complex rotation makes the first product coefficient vanish.
Projection then forces the second, a sum of squares, to vanish too. -/
theorem rigid_four : Rigid 3 := by
  intro x y hx hy inc
  obtain ⟨a, b, rfl⟩ : ∃ a b : Tower ℝ 3, x = mk a b := ⟨_, _, rfl⟩
  obtain ⟨u, v, rfl⟩ : ∃ u v : Tower ℝ 3, y = mk u v := ⟨_, _, rfl⟩
  obtain ⟨ha,hb,hab,hn,-⟩ := frame hx
  obtain ⟨hu,hv,-⟩ := frame hy
  let p := dot 3 u (a * b)
  let q := dot 3 v (a * b)
  have H : ann (mk a b) ≤ ann (cs q (-p) * mk u v) := by
    intro z hz
    change cs q (-p) * mk u v * z = 0
    exact cs_mul_mul_eq_zero (fun t : ℝ => mul_self_nonneg t)
      (show mk u v * z = 0 from inc hz) q (-p)
  rw [rotate hu hv] at H
  have hr : re 3 (q • u + -p • v) = 0 := by
    rw [← dot_one_right, dot_add_left, dot_smul_left, dot_smul_left,
      dot_one_right, dot_one_right, hu, hv, mul_zero, mul_zero, add_zero]
  have hc : dot 3 (q • u + -p • v) (a * b) = 0 := by
    rw [dot_add_left, dot_smul_left, dot_smul_left]
    change q * p + -p * q = 0
    ring
  obtain ⟨r,s,e⟩ := projectFrame hx H hr hc
  rw [rotate ha hb] at e
  have hax : dot 3 a (a * b) = 0 := dot_hbasis ha hb hab rfl hn.symm 1 3
  have hbx : dot 3 b (a * b) = 0 := dot_hbasis ha hb hab rfl hn.symm 2 3
  have E := congrArg (fun z => dot 3 z (a * b)) (mk_inj.mp e).2
  simp only [dot_add_left, dot_smul_left, dot_neg_left, hax, hbx, neg_zero,
    mul_zero, add_zero, neg_mul_neg] at E
  change q * q + p * p = 0 at E
  exact projectFrame hx inc hu (show p = 0 by nlinarith [sq_nonneg q])

/-- Only the level-five classification remains as a hypothesis. -/
theorem descent (base : Classified 3) {j : ℕ} (hj : 3 ≤ j) :
    Classified j ∧ Rigid j :=
  classify_from_five base rigid_four hj

end CayleyDickson.Tower.ComplexAxis
