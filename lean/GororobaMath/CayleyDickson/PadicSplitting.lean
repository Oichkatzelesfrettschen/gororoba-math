/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlternativeIdentities
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The levels at which the Cayley-Dickson tower over the p-adic numbers splits

Convention: the product of `Tower K k` is the Cayley-Dickson product
`(a, b) (c, d) = (a c - star d b, d a + b star c)` with the identity as the star of `K`, and
`dot k x x` is the norm form of `x`, the sum of the squares of its `2 ^ k` coordinates.
Mathlib gives `ℚ_[p]` no star, so the theorems take `StarRing ℚ_[p]`, and `TrivialStar ℚ_[p]` where
the product enters, as hypotheses; `starRingOfComm` satisfies both.

The norm of level `k` over `ℚ_[p]` is a sum of `2 ^ k` squares. It has a nontrivial zero at level 1
exactly for `p % 4 = 1`, at level 2 exactly for odd `p`, and at every level from 3 on for every
`p`. A nonzero `x` of norm 0 satisfies `x * star x = 0`, and at levels up to 3 every zero divisor
has norm 0, so the same list of levels decides where the tower over `ℚ_[p]` has zero divisors.

Zeros come from Hensel's lemma for `X ^ 2 - c`: a zero modulo `p` of `a ^ 2 + b ^ 2 + 1` lifts for
odd `p`, and `x ^ 2 = -7` has a root over `ℤ_[2]` near 1, which gives
`x ^ 2 + 2 ^ 2 + 1 + 1 + 1 = 0`. In the other direction, dividing by a coordinate of largest norm
makes one coordinate 1 and the others integral, and `1 + a ^ 2 + b ^ 2 + c ^ 2` has no zero modulo
8, nor `1 + a ^ 2` modulo a prime `p` with `p % 4 = 3`.

## Main results

* `Tower.exists_dot_self_eq_zero_padic_iff`: the levels with a nonzero element of norm 0.
* `Tower.exists_mul_eq_zero_iff_dot_self_eq_zero`: at levels up to 3 over a field, a nonzero `x` is
  a left zero divisor exactly when its norm is 0.
* `Tower.exists_mul_eq_zero_padic_iff`: the levels with zero divisors over `ℚ_[p]`.
-/

@[expose] public section

namespace CayleyDickson

open PadicInt

section Hensel

variable {p : ℕ} [Fact p.Prime]

/-- Hensel's lemma for `X ^ 2 - c`. -/
private theorem exists_sq_eq_of_norm_lt {a c : ℤ_[p]} (h : ‖a ^ 2 - c‖ < ‖2 * a‖ ^ 2) :
    ∃ z : ℤ_[p], z ^ 2 = c := by
  obtain ⟨z, hz, -⟩ := hensels_lemma
    (F := (Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℤ_[p])) (a := a)
    (by simpa [one_add_one_eq_two] using h)
  exact ⟨z, sub_eq_zero.1 (by simpa using hz)⟩

private theorem norm_lt_one_iff_toZMod_eq_zero (x : ℤ_[p]) : ‖x‖ < 1 ↔ toZMod x = 0 := by
  rw [← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

/-- For odd `p`, a `p`-adic integer whose residue is a nonzero square is a square. -/
private theorem exists_sq_eq_of_toZMod (hp : p ≠ 2) {c : ℤ_[p]} {r : ZMod p} (hr : r ≠ 0)
    (h : r ^ 2 = toZMod c) : ∃ z : ℤ_[p], z ^ 2 = c := by
  have hr' : toZMod (r.val : ℤ_[p]) = r := by rw [map_natCast, ZMod.natCast_zmod_val]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 h1))
  apply exists_sq_eq_of_norm_lt (a := (r.val : ℤ_[p]))
  have hu : ‖(2 : ℤ_[p]) * (r.val : ℤ_[p])‖ = 1 := by
    refine le_antisymm (norm_le_one _) (not_lt.1 fun hlt => ?_)
    rw [norm_lt_one_iff_toZMod_eq_zero, map_mul, hr', map_ofNat] at hlt
    exact mul_ne_zero h2 hr hlt
  rw [hu, one_pow, norm_lt_one_iff_toZMod_eq_zero, map_sub, map_pow, hr', h, sub_self]

/-- `-7` is a square in the 2-adic integers. -/
private theorem exists_sq_eq_neg_seven : ∃ z : ℤ_[2], z ^ 2 = -7 := by
  apply exists_sq_eq_of_norm_lt (a := 1)
  have h8 : ((1 : ℤ_[2]) ^ 2 - -7) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
  have h2 : (2 : ℤ_[2]) * 1 = ((2 : ℕ) : ℤ_[2]) ^ 1 := by norm_num
  rw [h8, h2, PadicInt.norm_p_pow, PadicInt.norm_p_pow]
  norm_num

/-- A nontrivial zero of a sum of squares over `ℚ_[p]` scales to an integral one with a coordinate
equal to 1. -/
private theorem exists_integral_of_sum_sq_eq_zero {n : ℕ} {f : Fin n → ℚ_[p]} (hf : f ≠ 0)
    (h : ∑ i, f i ^ 2 = 0) : ∃ g : Fin n → ℤ_[p], (∃ m, g m = 1) ∧ ∑ i, g i ^ 2 = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => ‖f i‖
  have hm0 : f m ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hj).trans_le (hm j))
  have hle : ∀ i, ‖f i / f m‖ ≤ 1 := fun i => by
    rw [norm_div]
    exact div_le_one_of_le₀ (hm i) (norm_nonneg _)
  choose g hg using fun i => (⟨⟨f i / f m, hle i⟩, rfl⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = f i / f m)
  refine ⟨g, ⟨m, Subtype.ext ?_⟩, Subtype.ext ?_⟩
  · rw [hg, div_self hm0, PadicInt.coe_one]
  · rw [PadicInt.coe_sum, PadicInt.coe_zero]
    simp only [PadicInt.coe_pow, hg, div_pow, ← Finset.sum_div, h, zero_div]

end Hensel

namespace Tower

section Field

variable {K : Type*} [Field K] [StarRing K]

/-- A nonzero element of norm 0 gives one at every higher level. -/
theorem exists_dot_self_eq_zero_mono {k l : ℕ} (hkl : k ≤ l)
    (h : ∃ x : Tower K k, x ≠ 0 ∧ dot k x x = 0) : ∃ x : Tower K l, x ≠ 0 ∧ dot l x x = 0 := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    obtain ⟨x, hx, h0⟩ := ih
    refine ⟨mk x 0, fun h => hx (mk_inj.1 (h.trans (zero_eq_mk l))).1, ?_⟩
    rw [dot_mk, h0, dot_zero_left, add_zero]

/-- A nonzero element of norm 0 is a left zero divisor, at every level. -/
theorem exists_mul_eq_zero_of_dot_self_eq_zero [TrivialStar K] {k : ℕ} {x : Tower K k}
    (hx : x ≠ 0) (h : dot k x x = 0) : ∃ y : Tower K k, y ≠ 0 ∧ x * y = 0 :=
  ⟨star x, star_ne_zero.2 hx, by rw [(mul_star_eq_dot k x).1, h, zero_smul]⟩

/-- At levels up to 3 over a field, a nonzero element is a left zero divisor exactly when its norm
is 0. -/
theorem exists_mul_eq_zero_iff_dot_self_eq_zero [TrivialStar K] {k : ℕ} (hk : k ≤ 3)
    {x : Tower K k} (hx : x ≠ 0) : (∃ y : Tower K k, y ≠ 0 ∧ x * y = 0) ↔ dot k x x = 0 := by
  refine ⟨?_, exists_mul_eq_zero_of_dot_self_eq_zero hx⟩
  rintro ⟨y, hy, h⟩
  refine by_contra fun h0 => hy (eq_zero_of_smul_eq_zero h0 ?_)
  rw [← star_mul_mul_of_le_three hk x y, h, mul_zero]

end Field

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- The element of level 2 with the given coordinates. -/
private def quad {K : Type*} (f : Fin 4 → K) : Tower K 2 :=
  mk (mk (k := 0) (f 0) (f 1)) (mk (k := 0) (f 2) (f 3))

private theorem exists_quad {K : Type*} (x : Tower K 2) : ∃ f : Fin 4 → K, x = quad f :=
  match x with
  | ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨![a, b, c, d], rfl⟩

private theorem dot_quad {K : Type*} [Field K] (f : Fin 4 → K) :
    dot 2 (quad f) (quad f) = ∑ i, f i ^ 2 := by
  change (f 0 * f 0 + f 1 * f 1) + (f 2 * f 2 + f 3 * f 3) = _
  rw [Fin.sum_univ_four]
  ring

private theorem quad_eq_zero {K : Type*} [NonAssocRing K] [StarRing K] : quad (0 : Fin 4 → K) = 0 :=
  rfl

private theorem exists_pair {K : Type*} (x : Tower K 1) :
    ∃ f : Fin 2 → K, x = mk (k := 0) (f 0) (f 1) :=
  match x with
  | ⟨a, b⟩ => ⟨![a, b], rfl⟩

private theorem dot_pair {K : Type*} [Field K] (f : Fin 2 → K) :
    dot 1 (mk (k := 0) (f 0) (f 1)) (mk (k := 0) (f 0) (f 1)) = ∑ i, f i ^ 2 := by
  change f 0 * f 0 + f 1 * f 1 = _
  rw [Fin.sum_univ_two]
  ring

/-- The square of a unit is 1 modulo 8 and every square is 0, 1 or 4; the `decide` below reads the
512 triples `(a, b, c)`. -/
private theorem sum_four_sq_ne_zero (h : Fin 4 → ZMod (2 ^ 3)) (m : Fin 4) (hm : h m = 1) :
    ∑ i, h i ^ 2 ≠ 0 := by
  have key : ∀ a b c : ZMod (2 ^ 3), 1 + a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by decide
  rw [Fin.sum_univ_four]
  intro h0
  match m, hm with
  | 0, hm => exact key (h 1) (h 2) (h 3) (by linear_combination h0 - (h 0 + 1) * hm)
  | 1, hm => exact key (h 0) (h 2) (h 3) (by linear_combination h0 - (h 1 + 1) * hm)
  | 2, hm => exact key (h 0) (h 1) (h 3) (by linear_combination h0 - (h 2 + 1) * hm)
  | 3, hm => exact key (h 0) (h 1) (h 2) (by linear_combination h0 - (h 3 + 1) * hm)

private theorem isSquare_neg_one_of_sum_sq (h : Fin 2 → ZMod p) (m : Fin 2) (hm : h m = 1)
    (h0 : ∑ i, h i ^ 2 = 0) : IsSquare (-1 : ZMod p) := by
  rw [Fin.sum_univ_two] at h0
  match m, hm with
  | 0, hm => exact ⟨h 1, by linear_combination (h 0 + 1) * hm - h0⟩
  | 1, hm => exact ⟨h 0, by linear_combination (h 1 + 1) * hm - h0⟩

/-- The quaternion level over `ℚ_[2]` has no nonzero element of norm 0. -/
theorem dot_self_ne_zero_level_two_two_adic [StarRing ℚ_[2]] {x : Tower ℚ_[2] 2} (hx : x ≠ 0) :
    dot 2 x x ≠ 0 := by
  intro h0
  obtain ⟨f, rfl⟩ := exists_quad x
  rw [dot_quad] at h0
  obtain ⟨g, ⟨m, hm⟩, hg⟩ := exists_integral_of_sum_sq_eq_zero
    (fun hf => hx (by rw [hf, quad_eq_zero])) h0
  refine sum_four_sq_ne_zero (fun i => toZModPow 3 (g i)) m (by rw [hm, map_one]) ?_
  have h8 := congrArg (toZModPow 3) hg
  rwa [map_sum, map_zero, Finset.sum_congr rfl fun i _ => map_pow _ _ _] at h8

/-- For odd `p` the quaternion level over `ℚ_[p]` has a nonzero element of norm 0. -/
theorem exists_dot_self_eq_zero_level_two_of_ne_two [StarRing ℚ_[p]] (hp : p ≠ 2) :
    ∃ x : Tower ℚ_[p] 2, x ≠ 0 ∧ dot 2 x x = 0 := by
  obtain ⟨r, s, hrs⟩ := ZMod.sq_add_sq p (-1)
  wlog hr : r ≠ 0 generalizing r s
  · rw [not_not] at hr
    refine this s r (by rw [add_comm, hrs]) ?_
    rintro rfl
    simp [hr] at hrs
  obtain ⟨z, hz⟩ := exists_sq_eq_of_toZMod hp (c := -((s.val : ℤ_[p]) ^ 2 + 1)) hr (by
    rw [map_neg, map_add, map_pow, map_one, map_natCast, ZMod.natCast_zmod_val]
    linear_combination hrs)
  have hz' : (z : ℚ_[p]) ^ 2 = -((s.val : ℚ_[p]) ^ 2 + 1) := by
    exact_mod_cast congrArg Subtype.val hz
  refine ⟨quad ![(z : ℚ_[p]), s.val, 1, 0], fun h => ?_, ?_⟩
  · exact one_ne_zero (α := ℚ_[p]) (mk_inj.1 (mk_inj.1 h).2).1
  · rw [dot_quad, Fin.sum_univ_four]
    change (z : ℚ_[p]) ^ 2 + (s.val : ℚ_[p]) ^ 2 + 1 ^ 2 + 0 ^ 2 = 0
    rw [hz']
    ring

/-- The octonion level over `ℚ_[2]` has a nonzero element of norm 0, from `x ^ 2 = -7`. -/
theorem exists_dot_self_eq_zero_level_three_two_adic [StarRing ℚ_[2]] :
    ∃ x : Tower ℚ_[2] 3, x ≠ 0 ∧ dot 3 x x = 0 := by
  obtain ⟨z, hz⟩ := exists_sq_eq_neg_seven
  have hz' : (z : ℚ_[2]) ^ 2 = -7 := by exact_mod_cast congrArg Subtype.val hz
  refine ⟨mk (quad ![(z : ℚ_[2]), 2, 1, 1]) (quad ![1, 0, 0, 0]), fun h => ?_, ?_⟩
  · exact one_ne_zero (α := ℚ_[2]) (mk_inj.1 (mk_inj.1 (mk_inj.1 h).2).1).1
  · rw [dot_mk, dot_quad, dot_quad, Fin.sum_univ_four, Fin.sum_univ_four]
    change ((z : ℚ_[2]) ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2) + (1 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2) = 0
    rw [hz']
    norm_num

/-- Level 1 over `ℚ_[p]` has a nonzero element of norm 0 exactly for `p % 4 = 1`. -/
theorem exists_dot_self_eq_zero_level_one_iff [StarRing ℚ_[p]] :
    (∃ x : Tower ℚ_[p] 1, x ≠ 0 ∧ dot 1 x x = 0) ↔ p % 4 = 1 := by
  constructor
  · intro h
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨x, hx, h0⟩ := exists_dot_self_eq_zero_mono one_le_two h
      exact dot_self_ne_zero_level_two_two_adic hx h0
    obtain ⟨x, hx, h0⟩ := h
    obtain ⟨f, rfl⟩ := exists_pair x
    rw [dot_pair] at h0
    obtain ⟨g, ⟨m, hm⟩, hg⟩ := exists_integral_of_sum_sq_eq_zero
      (fun hf => hx (by rw [hf]; rfl)) h0
    have hs := isSquare_neg_one_of_sum_sq (fun i => toZMod (g i)) m (by rw [hm, map_one]) (by
      have h1 := congrArg toZMod hg
      rwa [map_sum, map_zero, Finset.sum_congr rfl fun i _ => map_pow _ _ _] at h1)
    have h3 := ZMod.exists_sq_eq_neg_one_iff.1 hs
    have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
    omega
  · intro h
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
    obtain ⟨z, hz⟩ := exists_sq_eq_of_toZMod hp2 (c := -1) (r := r)
      (by rintro rfl; simp at hr) (by rw [map_neg, map_one, hr, sq])
    have hz' : (z : ℚ_[p]) ^ 2 = -1 := by exact_mod_cast congrArg Subtype.val hz
    refine ⟨mk (k := 0) (z : ℚ_[p]) (1 : ℚ_[p]), fun h => ?_, ?_⟩
    · exact one_ne_zero (α := ℚ_[p]) (mk_inj.1 h).2
    · change (z : ℚ_[p]) * z + 1 * 1 = 0
      linear_combination hz'

/-- The levels at which the norm of the tower over `ℚ_[p]` has a nontrivial zero. -/
theorem exists_dot_self_eq_zero_padic_iff [StarRing ℚ_[p]] {k : ℕ} :
    (∃ x : Tower ℚ_[p] k, x ≠ 0 ∧ dot k x x = 0) ↔
      3 ≤ k ∨ (k = 2 ∧ p ≠ 2) ∨ (k = 1 ∧ p % 4 = 1) := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    obtain ⟨h3, h2, h1⟩ := hk
    interval_cases k
    · obtain ⟨x, hx, h0⟩ := h
      exact hx (mul_self_eq_zero (M₀ := ℚ_[p]).1 h0)
    · exact h1 rfl (exists_dot_self_eq_zero_level_one_iff.1 h)
    · obtain rfl := h2 rfl
      obtain ⟨x, hx, h0⟩ := h
      exact dot_self_ne_zero_level_two_two_adic hx h0
  · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · refine exists_dot_self_eq_zero_mono h ?_
      by_cases hp : p = 2
      · subst hp
        exact exists_dot_self_eq_zero_level_three_two_adic
      · exact exists_dot_self_eq_zero_mono (Nat.le_succ 2)
          (exists_dot_self_eq_zero_level_two_of_ne_two hp)
    · exact exists_dot_self_eq_zero_level_two_of_ne_two h
    · exact exists_dot_self_eq_zero_level_one_iff.2 h

/-- The levels at which the tower over `ℚ_[p]` has zero divisors. -/
theorem exists_mul_eq_zero_padic_iff [StarRing ℚ_[p]] [TrivialStar ℚ_[p]] {k : ℕ} :
    (∃ x y : Tower ℚ_[p] k, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ↔
      3 ≤ k ∨ (k = 2 ∧ p ≠ 2) ∨ (k = 1 ∧ p % 4 = 1) := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    rcases le_total 3 k with hk | hk
    · exact Or.inl hk
    · exact exists_dot_self_eq_zero_padic_iff.1
        ⟨x, hx, (exists_mul_eq_zero_iff_dot_self_eq_zero hk hx).1 ⟨y, hy, h⟩⟩
  · intro h
    obtain ⟨x, hx, h0⟩ := exists_dot_self_eq_zero_padic_iff.2 h
    obtain ⟨y, hy, hxy⟩ := exists_mul_eq_zero_of_dot_self_eq_zero hx h0
    exact ⟨x, y, hx, hy, hxy⟩

end Padic

end Tower

end CayleyDickson
