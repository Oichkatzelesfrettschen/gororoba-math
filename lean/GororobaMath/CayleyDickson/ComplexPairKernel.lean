/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramExtremum

/-!
# Complex scalar pairs and annihilators

A quarter turn preserves the Gram operator. Polarizing this identity
gives the length factor for any complex scalar.
The two coordinates of a zero product give a balance of squared lengths.
Acting on the pair by 1 + i gives the balance for the sum and difference.
For a vector outside the product kernel these balances force equal lengths
and zero real inner product of the scalars. The sum of their squares then
vanishes by the identity

    |α² + β²|² = (|α|² - |β|²)² + 4 ⟨α, β⟩².

Here i in the rotation is the unit of the doubled algebra. The scalars
themselves belong to the complex line of the preceding level.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module GramExtremum

variable {k : ℕ} {p q : Tower ℝ k}

private theorem scale_dot (hp : star p = -p) (hq : star q = -q)
    (r s : ℝ) (x : Tower ℝ (k + 1)) :
    dot _ (cs r s * mk p q * x) (cs r s * mk p q * x) =
      (r ^ 2 + s ^ 2) * dot _ (mk p q * x) (mk p q * x) := by
  have rot {a b : Tower ℝ k} (ha : star a = -a) (hb : star b = -b) :
      dot _ (mk b (-a) * x) (mk b (-a) * x) = dot _ (mk a b * x) (mk a b * x) := by
    rw [← gpair, spin ha hb, gpair]
  have h := rot (a := p + q) (b := q + -p)
    (by rw [star_add, hp, hq, neg_add]) (by rw [star_add, star_neg, hp, hq, neg_add])
  rw [neg_add, ← add_mk, ← add_mk, show mk (-p) (-q) = -mk p q by rw [neg_mk]] at h
  simp only [add_mul, neg_mul, dot_add_left, dot_add_right, dot_neg_left, dot_neg_right] at h
  have hz : dot _ (mk p q * x) (mk q (-p) * x) = 0 := by
    linarith only [h, dot_comm _ (mk p q * x) (mk q (-p) * x)]
  rw [cs, add_mul, smul_mul_assoc', one_mul, smul_mul_assoc',
    iota_mul_mk_of_star_eq_neg hp hq, add_mul, smul_mul_assoc', smul_mul_assoc']
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
    rot hp hq, hz, (dot_comm _ (mk p q * x) (mk q (-p) * x)).symm]
  ring

private theorem scaled_balance (hp : star p = -p) (hq : star q = -q)
    {r s u v : ℝ} {x y : Tower ℝ (k + 1)}
    (h : mk (cs r s * mk p q) (cs u v * mk p q) * mk x y = 0) :
    (r ^ 2 + s ^ 2 - (u ^ 2 + v ^ 2)) *
      (dot _ (mk p q * x) (mk p q * x) + dot _ (mk p q * y) (mk p q * y)) = 0 := by
  rw [mk_mul_mk, zero_eq_mk, mk_inj] at h
  have h1 := congrArg (fun z : Tower ℝ (k + 1) => dot _ z z) (sub_eq_zero.mp h.1)
  have h2 := congrArg (fun z : Tower ℝ (k + 1) => dot _ z z) (eq_neg_of_add_eq_zero_left h.2)
  change dot _ _ _ = dot _ (star y * _) (star y * _) at h1
  rw [dot_star_mul_self, dot_mul_self_comm y, scale_dot hp hq, scale_dot hp hq] at h1
  change dot _ _ _ = dot _ (-_) (-_) at h2
  rw [dot_neg_left, dot_neg_right, neg_neg, dot_mul_self_comm y,
    dot_mul_self_comm _ (star x), dot_star_mul_self, dot_mul_self_comm x,
    scale_dot hp hq, scale_dot hp hq] at h2
  linear_combination h1 + h2

private theorem scaled_star (hp : star p = -p) (hq : star q = -q) (r s : ℝ) :
    star (cs r s * mk p q) = -(cs r s * mk p q) := by
  rw [cs, add_mul, smul_mul_assoc', one_mul, smul_mul_assoc',
    iota_mul_mk_of_star_eq_neg hp hq, star_add, star_smul', star_smul',
    star_mk_of_pure hp, star_mk_of_pure hq, smul_neg, smul_neg, neg_add]

/-- Theorem 10.1 of Biss, Dugger and Isaksen. The two real coordinates of
the sum of the scalar squares cannot both vanish. -/
theorem mk_cs_mul_eq_zero_iff (hp : star p = -p) (hq : star q = -q)
    {r s u v : ℝ} (hs : r ^ 2 - s ^ 2 + (u ^ 2 - v ^ 2) ≠ 0 ∨
      2 * (r * s + u * v) ≠ 0) (x y : Tower ℝ (k + 1)) :
    mk (cs r s * mk p q) (cs u v * mk p q) * mk x y = 0 ↔
      mk p q * x = 0 ∧ mk p q * y = 0 := by
  have hsq : ∀ t : ℝ, 0 ≤ t * t := fun t => mul_self_nonneg t
  refine ⟨fun h => ?_, fun h => mk_cs_mul_eq_zero_of_mul_eq_zero hsq h.1 h.2 r s u v⟩
  have hb := scaled_balance hp hq h
  have hrot := cs_mul_mul_eq_zero hsq h 1 1
  have hcs (a b c d : ℝ) : cs (a + c) (b + d) = (cs a b + cs c d : Tower ℝ (k + 1)) := by
    rw [cs, cs, cs, add_smul, add_smul]
    abel
  have hsub : cs (u - r) (v - s) = (cs u v - cs r s : Tower ℝ (k + 1)) := by
    rw [cs, cs, cs, sub_smul, sub_smul]
    abel
  have hr : mk (cs (r + u) (s + v) * mk p q) (cs (u - r) (v - s) * mk p q) *
      mk x y = 0 := by
    rw [hcs, hsub, add_mul, sub_mul, sub_eq_add_neg, ← add_mk,
      ← iota_mul_mk_of_star_eq_neg (scaled_star hp hq r s) (scaled_star hp hq u v)]
    simpa only [cs, one_smul, add_mul, one_mul] using hrot
  have hc := scaled_balance hp hq hr
  have hz : dot _ (mk p q * x) (mk p q * x) + dot _ (mk p q * y) (mk p q * y) = 0 := by
    by_contra hn
    have h1 := (mul_eq_zero.mp hb).resolve_right hn
    have h2 := (mul_eq_zero.mp hc).resolve_right hn
    have he : (r ^ 2 - s ^ 2 + (u ^ 2 - v ^ 2)) ^ 2 + (2 * (r * s + u * v)) ^ 2 = 0 := by
      linear_combination (r ^ 2 + s ^ 2 - (u ^ 2 + v ^ 2)) * h1 + (r*u + s*v) * h2
    rcases hs with hne | hne <;> apply hne <;> nlinarith
  have h1 := dot_self_nonneg hsq _ (mk p q * x)
  have h2 := dot_self_nonneg hsq _ (mk p q * y)
  exact ⟨eq_zero_of_dot_self_eq_zero hsq (by linarith),
    eq_zero_of_dot_self_eq_zero hsq (by linarith)⟩

/-- The nonisotropic complex pair doubles the original nullity. -/
theorem finrank_ker_mk_cs (hp : star p = -p) (hq : star q = -q)
    {r s u v : ℝ} (hs : r ^ 2 - s ^ 2 + (u ^ 2 - v ^ 2) ≠ 0 ∨
      2 * (r * s + u * v) ≠ 0) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2)
      (mk (cs r s * mk p q) (cs u v * mk p q)))) =
      2 * finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk p q))) :=
  finrank_ker_mulLeft_eq_two_mul _ _ (LinearEquiv.refl ℝ _) (mk_cs_mul_eq_zero_iff hp hq hs)

end CayleyDickson.Tower
