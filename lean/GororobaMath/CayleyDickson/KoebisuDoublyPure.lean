/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.KoebisuPolynomial
public import GororobaMath.CayleyDickson.DoublyPureDeterminant

/-!
# Koebisu's polynomial of degree 14 on doubly pure elements

Koebisu, arXiv 2608.08232v1, defines `D_14` through Newton's identities from the traces of the
powers of `L_aᵀ L_a` and proves `det L_a = |a|⁴ D_14(a)²` (`Tower.Koebisu.D14`,
`Tower.Koebisu.determinant`). On a doubly pure `y = mk p q` with `z = p + i q` the determinant is
`N⁴ |Q(z) G(z)|⁴` with `N = |p|² + |q|²` (`Tower.det_mulLeft_level_five`). Both `D_14` and
`N |Q(z) G(z)|²` are nonnegative, so they agree.

## Main results

* `Tower.Koebisu.D14_nonneg`: `0 ≤ D_14(a)` for every `a`.
* `Tower.Koebisu.D14_mk`: `D_14(y) = N |Q(z)|² |G(z)|²` for every doubly pure `y`.
-/

@[expose] public section

namespace CayleyDickson.Tower.Koebisu

open Matrix PfaffianSixteen

theorem gram_posSemidef (a : Tower ℝ 5) : (gram a).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self
    (LinearMap.toMatrix (basis ℝ 5) (basis ℝ 5) (mulLeft ℝ 5 a))
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem D14_nonneg (a : Tower ℝ 5) : 0 ≤ D14 a := by
  obtain ⟨s, hc, hs⟩ := reduce a
  rw [D14, identify a hs, ← hc, newton_top]
  refine Multiset.prod_nonneg fun v hv => ?_
  have h1 : v ∈ spectrum a := by
    rw [hs, Multiset.mem_nsmul]
    exact ⟨by norm_num, Multiset.mem_cons_of_mem hv⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h1
  exact (gram_posSemidef a).eigenvalues_nonneg i

theorem D14_zero : D14 0 = 0 := by
  have h0 : (basis ℝ 5).equivFun (0 : Tower ℝ 5) = 0 := by
    rw [_root_.map_zero]
  rw [D14, ← elementary_eval, h0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  by_contra hc
  have h := elementary_degree 7 hc
  rw [_root_.map_zero] at h
  norm_num at h

/-- On a doubly pure `y = mk p q` with `z = p + i q`, the polynomial of Koebisu factors as
`D_14(y) = N |Q(z)|² |G(z)|²`, `N = |p|² + |q|²`. -/
theorem D14_mk {p q : Tower ℝ 4} (hp : re 4 p = 0) (hq : re 4 q = 0) :
    D14 (mk p q) = (dot 4 p p + dot 4 q q) *
      (‖qv (coordinateFive p q)‖ ^ 2 * ‖gv (coordinateFive p q)‖ ^ 2) := by
  by_cases hy : (mk p q : Tower ℝ 5) = 0
  · obtain ⟨rfl, rfl⟩ := (mk_inj (a := p) (b := q) (c := 0) (d := 0)).1 hy
    rw [hy, D14_zero, dot_zero_left, add_zero, zero_mul]
  have hN : (0 : ℝ) < dot 4 p p + dot 4 q q := by
    have h0 : dot 5 (mk p q) (mk p q) = dot 4 p p + dot 4 q q := dot_mk p q p q
    refine lt_of_le_of_ne (add_nonneg (dot_self_nonneg (fun r => mul_self_nonneg r) _ p)
      (dot_self_nonneg (fun r => mul_self_nonneg r) _ q)) fun h => hy ?_
    exact eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) (h0.trans h.symm)
  have h1 := determinant (mk p q)
  rw [det_mulLeft_level_five hp hq, show dot 5 (mk p q) (mk p q) = dot 4 p p + dot 4 q q from
    dot_mk p q p q, norm_mul] at h1
  rw [← sq_eq_sq₀ (D14_nonneg _) (by positivity)]
  refine mul_left_cancel₀ (pow_ne_zero 2 hN.ne') ?_
  rw [← h1]
  ring

end CayleyDickson.Tower.Koebisu
