/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.HalfSupportNullity

/-!
# The boundary value of the half-support nullity

Convention: `Tower ℝ k` carries the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `N(a)` is the dimension of the kernel of left multiplication by
`a`, and `Tower.dot` is the coordinate inner product.

`finrank_ker_mulLeft_low_unit` gives `N((p, 0), (0, t)) = 2 dim {x | star p (p x) = t² x}` for pure
`p` and real `t ≠ 0` with `|p|² ≠ t²`. On the boundary `|p|² = t²` the eigenspace contains the plane
spanned by `1` and `p`. Left and right multiplication by `p` agree on that plane and differ by a
sign on its orthogonal complement, so the mixed system loses exactly the plane and the nullity
drops by `4`.

Main results:

- `finrank_ker_mulLeft_low_unit_of_eq`: `N((p, 0), (0, t)) + 4 = 2 dim {x | star p (p x) = t² x}`
  for pure `p` and real `t ≠ 0` with `|p|² = t²`, at every level.
- `finrank_ker_mulLeft_low_unit_mod_eight`: that nullity is `4` modulo `8` once `p` has level at
  least `2`, so the hypothesis `|p| ≠ 1` of `eight_dvd_finrank_ker_mulLeft_low_e` is needed.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Module

variable {k : ℕ}

/-- If `T` is the part of `S` on which `f` vanishes and `f` maps `S` onto its target `W`, then
`dim T + dim W = dim S`. -/
theorem finrank_add_finrank_of_ker {E W : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (S T : Submodule ℝ E) (f : E →ₗ[ℝ] W) (h : ∀ x, x ∈ T ↔ x ∈ S ∧ f x = 0)
    (hs : ∀ w, ∃ x ∈ S, f x = w) : finrank ℝ T + finrank ℝ W = finrank ℝ S := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have h2 : LinearMap.range (f.domRestrict S) = ⊤ :=
    LinearMap.range_eq_top.2 fun w => by
      obtain ⟨x, hx, e⟩ := hs w
      exact ⟨⟨x, hx⟩, e⟩
  have h3 : LinearMap.ker (f.domRestrict S) = T.comap S.subtype := by
    ext x
    exact ⟨fun hx => (h x).2 ⟨x.2, hx⟩, fun hx => ((h x).1 hx).2⟩
  have h4 : finrank ℝ (T.comap S.subtype) = finrank ℝ T :=
    (Submodule.comapSubtypeEquivOfLe fun x hx => ((h x).1 hx).1).finrank_eq
  rw [h2, finrank_top, h3, h4] at h1
  omega

/-- The mixed system of `p` and a real `t ≠ 0` is the part of the aligned system whose first entry
is orthogonal to `1` and to `p`. -/
theorem mem_mixedSystem_real_iff {p : Tower ℝ k} (hp : star p = -p) {t : ℝ} (ht : t ≠ 0)
    (x : Tower ℝ k × Tower ℝ k) : x ∈ mixedSystem p (t • 1) ↔
      x ∈ alignedSystem p (t • 1) ∧ re k x.1 = 0 ∧ dot k x.1 p = 0 := by
  have hst : star (t • (1 : Tower ℝ k)) = t • 1 := by rw [star_smul', star_one]
  have hre : ∀ x : Tower ℝ k, dot k (p * x) 1 = -dot k x p := fun x => by
    rw [dot_mul_left_of_star_eq_neg hp, mul_one]
  have hre' : ∀ x : Tower ℝ k, dot k (x * p) 1 = -dot k x p := fun x => by
    rw [dot_mul_right_of_star_eq_neg hp, one_mul]
  have hP : 0 ≤ dot k p p := dot_self_nonneg (fun t : ℝ => mul_self_nonneg t) k p
  have hpos : 0 < dot k p p + t ^ 2 := by positivity
  obtain ⟨c, d⟩ := x
  change p * c = star (t • (1 : Tower ℝ k)) * d ∧ d * p = t • (1 : Tower ℝ k) * c ↔
    (p * c = star (t • (1 : Tower ℝ k)) * d ∧ p * d = -(t • (1 : Tower ℝ k) * c)) ∧
      re k c = 0 ∧ dot k c p = 0
  rw [hst, smul_mul_assoc', smul_mul_assoc', one_mul, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have b1 := dot_mul_self_left k p c
    have b2 := hre c
    have b3 := dot_mul_self_right k d p
    have b4 := hre' d
    rw [h1, dot_smul_left] at b1 b2
    rw [h2, dot_smul_left] at b3 b4
    rw [dot_one_right] at b2 b4
    have hd : re k d = 0 := by
      have : (dot k p p + t ^ 2) * re k d = 0 := by linear_combination -b3 + t * b2
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    have hc : re k c = 0 := by
      have : (dot k p p + t ^ 2) * re k c = 0 := by linear_combination -b1 + t * b4
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    have hdp : dot k d p = 0 := by rw [hc, mul_zero] at b4; linarith
    have hcp : dot k c p = 0 := by rw [hd, mul_zero] at b2; linarith
    exact ⟨⟨h1, by rw [mul_eq_neg_mul_of_orthogonal hp hd hdp, h2]⟩, hc, hcp⟩
  · rintro ⟨⟨h1, h2⟩, hc, hcp⟩
    have b1 := dot_mul_self_left k p c
    have b2 := hre c
    rw [h1, dot_smul_left] at b1 b2
    rw [dot_one_right, hcp, neg_zero] at b2
    rw [hc, mul_zero] at b1
    have hd : re k d = 0 := (mul_eq_zero.1 b2).resolve_left ht
    have hdp : dot k d p = 0 := (mul_eq_zero.1 b1).resolve_left ht
    exact ⟨h1, by rw [← neg_inj, ← mul_eq_neg_mul_of_orthogonal hp hd hdp, h2]⟩

/-- On the boundary `|p|² = t²` the aligned system holds `(1, t⁻¹ p)` and `(p, -t)`, so the pair
`(Re c, ⟨c, p⟩)` takes every value on it. -/
theorem exists_mem_alignedSystem_real {p : Tower ℝ k} (hp : star p = -p) {t : ℝ} (ht : t ≠ 0)
    (hpt : dot k p p = t ^ 2) (w : ℝ × ℝ) : ∃ x ∈ alignedSystem p (t • 1),
      re k x.1 = w.1 ∧ dot k x.1 p = w.2 := by
  have hst : star (t • (1 : Tower ℝ k)) = t • 1 := by rw [star_smul', star_one]
  have hpp : p * p = (-t ^ 2) • (1 : Tower ℝ k) := by rw [mul_self_of_star_eq_neg hp, hpt]
  have hp0 : re k p = 0 := by
    have h := dot_mul_left_of_star_eq_neg hp (1 : Tower ℝ k) 1
    rw [mul_one, dot_one_right, dot_one_left] at h
    linarith
  have m1 : ((1 : Tower ℝ k), t⁻¹ • p) ∈ alignedSystem p (t • 1) := by
    change p * 1 = star (t • (1 : Tower ℝ k)) * (t⁻¹ • p) ∧
      p * (t⁻¹ • p) = -(t • (1 : Tower ℝ k) * 1)
    refine ⟨?_, ?_⟩
    · rw [hst, smul_mul_assoc', one_mul, mul_one, smul_smul, mul_inv_cancel₀ ht, one_smul]
    · rw [mul_smul_comm', hpp, smul_smul, mul_one, ← neg_smul]
      congr 1
      field_simp
  have m2 : (p, -(t • (1 : Tower ℝ k))) ∈ alignedSystem p (t • 1) := by
    change p * p = star (t • (1 : Tower ℝ k)) * -(t • (1 : Tower ℝ k)) ∧
      p * -(t • (1 : Tower ℝ k)) = -(t • (1 : Tower ℝ k) * p)
    refine ⟨?_, ?_⟩
    · rw [hst, hpp, mul_neg, smul_mul_assoc', one_mul, smul_smul, ← neg_smul]
      congr 1
      ring
    · rw [mul_neg, mul_smul_comm', mul_one, smul_mul_assoc', one_mul]
  refine ⟨w.1 • ((1 : Tower ℝ k), t⁻¹ • p) + (w.2 / t ^ 2) • (p, -(t • (1 : Tower ℝ k))),
    Submodule.add_mem _ (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ m2), ?_, ?_⟩
  · change re k (w.1 • (1 : Tower ℝ k) + (w.2 / t ^ 2) • p) = w.1
    rw [← dot_one_right, dot_add_left, dot_smul_left, dot_smul_left, dot_one_right, dot_one_right,
      hp0, re_one, mul_one, mul_zero, add_zero]
  · change dot k (w.1 • (1 : Tower ℝ k) + (w.2 / t ^ 2) • p) p = w.2
    rw [dot_add_left, dot_smul_left, dot_smul_left, dot_one_left, hp0, hpt, mul_zero, zero_add]
    field_simp

/-- `N((p, 0), (0, t)) + 4 = 2 dim {x | star p (p x) = t² x}` for pure `p` and real `t ≠ 0` with
`|p|² = t²`. -/
theorem finrank_ker_mulLeft_low_unit_of_eq {p : Tower ℝ k} (hp : star p = -p) {t : ℝ} (ht : t ≠ 0)
    (hpt : dot k p p = t ^ 2) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p 0) (mk 0 (t • 1))))) + 4 =
      2 * finrank ℝ (End.eigenspace (gramEnd p) (t ^ 2)) := by
  let f : (Tower ℝ k × Tower ℝ k) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (dot k x.1 1, dot k x.1 p)
      map_add' := fun _ _ => Prod.ext (dot_add_left k _ _ _) (dot_add_left k _ _ _)
      map_smul' := fun _ _ => Prod.ext (dot_smul_left k _ _ _) (dot_smul_left k _ _ _) }
  have h := finrank_add_finrank_of_ker (alignedSystem p (t • 1)) (mixedSystem p (t • 1)) f
    (fun x => by
      rw [mem_mixedSystem_real_iff hp ht x, ← dot_one_right k x.1]
      exact and_congr_right fun _ => (Prod.ext_iff (x := f x) (y := 0)).symm)
    (fun w => by
      obtain ⟨x, hx, h1, h2⟩ := exists_mem_alignedSystem_real hp ht hpt w
      exact ⟨x, hx, Prod.ext ((dot_one_right k x.1).trans h1) h2⟩)
  rw [finrank_prod, finrank_self] at h
  rw [finrank_ker_low_high_eq_two_mul hp, ← finrank_alignedSystem_real hp ht]
  omega

/-- For pure `p` of level at least `2` and real `t ≠ 0` with `|p|² = t²`, the nullity of
`((p, 0), (0, t))` is `4` modulo `8`. -/
theorem finrank_ker_mulLeft_low_unit_mod_eight (hk : 1 ≤ k) {p : Tower ℝ (k + 1)}
    (hp : star p = -p) {t : ℝ} (ht : t ≠ 0) (hpt : dot (k + 1) p p = t ^ 2) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1 + 2) (mk (mk p 0) (mk 0 (t • 1))))) % 8 = 4 := by
  have h1 := finrank_ker_mulLeft_low_unit_of_eq hp ht hpt
  have h2 := four_dvd_finrank_eigenspace_gramEnd hk p (t ^ 2)
  omega

end Tower

end CayleyDickson
