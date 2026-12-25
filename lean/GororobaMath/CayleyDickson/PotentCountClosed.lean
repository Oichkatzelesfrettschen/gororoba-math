/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.PotentCountGeneral
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# The closed count of the solutions of `x ^ m = x` over a finite field

`Tower.card_leftPow_eq_self` counts the solutions by a sum over the quadratics
`X ^ 2 - 2 a X + b` that divide `X ^ m - X`. Here that sum is evaluated for `m ≥ 2` with
`g = gcd (m - 1) (q - 1)` and `G = gcd (m - 1) (q ^ 2 - 1)`:

* `g (g + 1) / 2` of them have two roots in `F` (`two_mul_card_split`), one for each pair of
  distinct solutions of `c ^ m = c`;
* `(G - g) / 2` are irreducible (`two_mul_card_irreducible`), one for each conjugate pair of
  solutions in the quadratic extension outside `F`;
* `g` have a double root when `m - 1 = 0` in `F`, and none otherwise (`card_double`).
-/

@[expose] public section

namespace CayleyDickson

namespace PotentCount

open Polynomial Finset

/-- In a finite cyclic group `gcd d |G|` elements satisfy `u ^ d = 1`. -/
theorem card_pow_eq_one (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] (d : ℕ) :
    Nat.card {u : G // u ^ d = 1} = d.gcd (Nat.card G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hr : (powMonoidHom d : G →* G).range = Subgroup.zpowers (g ^ d) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, by
        simp only [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]⟩
    · intro hy
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ⟨g ^ k, by simp only [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]⟩
  have hi : (powMonoidHom d : G →* G).range.index = d.gcd (Nat.card G) := by
    have ht : Subgroup.zpowers g = ⊤ := (Subgroup.eq_top_iff' _).mpr hg
    have ho : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [hr, ← ho, ← zpow_natCast, Subgroup.index_zpowers_zpow ht, Int.gcd_natCast_natCast]
  have h1 := (powMonoidHom d : G →* G).ker.card_mul_index
  have h2 := (powMonoidHom d : G →* G).range.card_mul_index
  rw [Subgroup.index_ker] at h1
  have h3 : Nat.card (powMonoidHom d : G →* G).ker =
      (powMonoidHom d : G →* G).range.index := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (powMonoidHom d : G →* G).range)) ?_
    rw [h1, ← h2, mul_comm]
  rw [← hi, ← h3]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by
    rw [MonoidHom.mem_ker, powMonoidHom_apply])

/-- Over a finite field `gcd (m - 1) (q - 1) + 1` elements satisfy `c ^ m = c`, for `m ≥ 2`. -/
theorem card_pow_eq_self (K : Type*) [Field K] [Finite K] {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {c : K // c ^ m = c} = (m - 1).gcd (Nat.card K - 1) + 1 := by
  classical
  have := Fintype.ofFinite K
  have hu : Nat.card Kˣ = Nat.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [← hu, ← card_pow_eq_one Kˣ (m - 1), ← Finite.card_option]
  refine Nat.card_congr (Equiv.ofBijective
    (fun o : Option {u : Kˣ // u ^ (m - 1) = 1} =>
      (o.elim ⟨0, zero_pow (by lia)⟩ fun u => ⟨(u.1 : K), by
        have h : ((u.1 : K)) ^ (m - 1) = 1 := by
          rw [← Units.val_pow_eq_pow_val, u.2, Units.val_one]
        calc ((u.1 : K)) ^ m = (u.1 : K) ^ (m - 1 + 1) := by congr 1; lia
          _ = u.1 := by rw [pow_succ, h, one_mul]⟩ : {c : K // c ^ m = c}))
    ⟨?_, ?_⟩).symm
  · rintro (_ | u) (_ | v) h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm v.1.ne_zero
    · exact absurd (congrArg Subtype.val h) u.1.ne_zero
    · exact congrArg some (Subtype.ext (Units.ext (congrArg Subtype.val h)))
  · rintro ⟨c, hc⟩
    by_cases h0 : c = 0
    · exact ⟨none, Subtype.ext h0.symm⟩
    · refine ⟨some ⟨Units.mk0 c h0, Units.ext ?_⟩, rfl⟩
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      refine mul_right_cancel₀ h0 ?_
      rw [← pow_succ, one_mul, show m - 1 + 1 = m by lia, hc]

section Quadratics

variable {F : Type*} [Field F]

/-- The quadratic `X ^ 2 - 2 a X + b` of the pair `(a, b)`. -/
noncomputable def quadratic (p : F × F) : F[X] := X ^ 2 - C (2 * p.1) * X + C p.2

theorem quadratic_monic (p : F × F) : (quadratic p).Monic := by
  unfold quadratic
  monicity!

theorem quadratic_natDegree (p : F × F) : (quadratic p).natDegree = 2 := by
  unfold quadratic
  compute_degree!

/-- `z` is a root exactly when `(z - a) ^ 2 = a ^ 2 - b`. -/
theorem aeval_quadratic_eq_zero_iff {K : Type*} [Field K] [Algebra F K] (p : F × F) (z : K) :
    aeval z (quadratic p) = 0 ↔
      (z - algebraMap F K p.1) ^ 2 = algebraMap F K (p.1 ^ 2 - p.2) := by
  simp only [quadratic, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat]
  constructor <;> intro h <;> linear_combination h

theorem aeval_pow_sub_X_eq_zero_iff {K : Type*} [Field K] [Algebra F K] (m : ℕ) (z : K) :
    aeval z (X ^ m - X : F[X]) = 0 ↔ z ^ m = z := by
  rw [map_sub, map_pow, aeval_X, sub_eq_zero]

/-- A factorization `(X - r) (X - s)` over `F`. -/
theorem quadratic_eq_mul {p : F × F} {r s : F} (h1 : r + s = 2 * p.1) (h2 : r * s = p.2) :
    quadratic p = (X - C r) * (X - C s) := by
  rw [quadratic, ← h1, ← h2, C_add, C_mul]
  ring

theorem quadratic_dvd_iff_of_ne {p : F × F} {r s : F} (h1 : r + s = 2 * p.1) (h2 : r * s = p.2)
    (hrs : r ≠ s) (m : ℕ) : quadratic p ∣ X ^ m - X ↔ r ^ m = r ∧ s ^ m = s := by
  have hroot (c : F) : X - C c ∣ X ^ m - X ↔ c ^ m = c := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
  rw [quadratic_eq_mul h1 h2, ← hroot r, ← hroot s]
  exact ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩, fun h =>
    (pairwise_coprime_X_sub_C Function.injective_id hrs).mul_dvd h.1 h.2⟩

variable [Fintype F] [DecidableEq F]

open scoped Classical in
/-- The pairs whose quadratic divides `X ^ m - X`. -/
noncomputable def pairs (F : Type*) [Field F] [Fintype F] (m : ℕ) : Finset (F × F) :=
  univ.filter fun p => quadratic p ∣ X ^ m - X

omit [DecidableEq F] in
theorem mem_pairs {m : ℕ} {p : F × F} : p ∈ pairs F m ↔ quadratic p ∣ X ^ m - X := by
  simp only [pairs, mem_filter, mem_univ, true_and]

theorem two_mul_card_split (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    2 * #{p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = 1} =
      (m - 1).gcd (Fintype.card F - 1) * ((m - 1).gcd (Fintype.card F - 1) + 1) := by
  classical
  set S : Finset F := {c | c ^ m = c} with hS
  have hc : #S = (m - 1).gcd (Fintype.card F - 1) + 1 := by
    rw [← Nat.card_eq_fintype_card, ← card_pow_eq_self F hm, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hf := card_eq_sum_card_fiberwise (f := fun rs : F × F => ((rs.1 + rs.2) / 2, rs.1 * rs.2))
    (s := S.offDiag) (t := {p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = 1}) (by
      rintro ⟨r, s⟩ h
      obtain ⟨hr, hs, hrs⟩ := mem_offDiag.mp (mem_coe.mp h)
      simp only [hS, mem_filter, mem_univ, true_and] at hr hs
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_pairs.mpr ?_, ?_⟩)
      · exact (quadratic_dvd_iff_of_ne (r := r) (s := s) (by field_simp) rfl hrs m).mpr ⟨hr, hs⟩
      · have hd : ((r + s) / 2) ^ 2 - r * s = ((r - s) / 2) ^ 2 := by field_simp; ring
        change quadraticChar F (((r + s) / 2) ^ 2 - r * s) = 1
        rw [hd, map_pow]
        exact quadraticChar_sq_one (div_ne_zero (sub_ne_zero.mpr hrs) h2))
  have h2' : ∀ p ∈ ({p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = 1} : Finset (F × F)),
      #{rs ∈ S.offDiag | ((rs.1 + rs.2) / 2, rs.1 * rs.2) = p} = 2 := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    rw [mem_pairs] at hp1
    have hd0 : a ^ 2 - b ≠ 0 := fun h => by
      rw [h, quadraticChar_zero] at hp2
      exact zero_ne_one hp2
    obtain ⟨δ, hδ⟩ := (quadraticChar_one_iff_isSquare hd0).mp hp2
    have hδ0 : δ ≠ 0 := fun h => hd0 (by rw [hδ, h, mul_zero])
    have hne : a + δ ≠ a - δ := fun h => mul_ne_zero h2 hδ0 (by linear_combination h)
    have hmem := (quadratic_dvd_iff_of_ne (p := (a, b)) (r := a + δ) (s := a - δ) (by ring)
      (by linear_combination hδ) hne m).mp hp1
    rw [show ({rs ∈ S.offDiag | ((rs.1 + rs.2) / 2, rs.1 * rs.2) = (a, b)} : Finset (F × F)) =
      {(a + δ, a - δ), (a - δ, a + δ)} from ?_, card_pair]
    · intro h
      exact hne (congrArg Prod.fst h)
    · ext ⟨r, s⟩
      simp only [hS, mem_filter, mem_offDiag, mem_univ, true_and, Prod.mk.injEq, mem_insert,
        mem_singleton]
      constructor
      · rintro ⟨_, h1, h3⟩
        have h1' : r + s = 2 * a := by rw [← h1]; field_simp
        have h4 : (r - a - δ) * (r - a + δ) = 0 := by
          linear_combination r * h1' - h3 + hδ
        rcases mul_eq_zero.mp h4 with h | h
        · exact Or.inl ⟨by linear_combination h, by linear_combination h1' - h⟩
        · exact Or.inr ⟨by linear_combination h, by linear_combination h1' - h⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hmem.1, hmem.2, hne⟩, by field_simp; ring, by linear_combination hδ⟩
        · exact ⟨⟨hmem.2, hmem.1, hne.symm⟩, by field_simp; ring, by linear_combination hδ⟩
  rw [sum_congr rfl h2', sum_const, smul_eq_mul, offDiag_card, hc] at hf
  rw [mul_comm, ← hf, Nat.sub_eq_of_eq_add]
  ring

/-- The count of the irreducible quadratics, read in a quadratic extension `K`. -/
theorem two_mul_card_irreducible_of_extension (K : Type*) [Field K] [Algebra F K] [Fintype K]
    (hK : Nat.card K = Fintype.card F ^ 2) (hrank : Module.finrank F K = 2)
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    2 * #{p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = -1} +
      (m - 1).gcd (Fintype.card F - 1) = (m - 1).gcd (Fintype.card F ^ 2 - 1) := by
  classical
  have : Module.Finite F K := Module.finite_of_finrank_pos (by rw [hrank]; exact two_pos)
  have h2K : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap F K) 2]
    exact (_root_.map_ne_zero _).mpr h2
  have hchar : ringChar F ≠ 2 := fun h => h2 (by
    have := ringChar.Nat.cast_ringChar (R := F)
    rwa [h, Nat.cast_ofNat] at this)
  set S : Finset K := {z | z ^ m = z} with hS
  set A : Finset K := {z ∈ S | z ∉ Set.range (algebraMap F K)} with hA
  have hSc : #S = (m - 1).gcd (Fintype.card F ^ 2 - 1) + 1 := by
    rw [← hK, ← card_pow_eq_self K hm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hBc : #{z ∈ S | ¬ z ∉ Set.range (algebraMap F K)} =
      (m - 1).gcd (Fintype.card F - 1) + 1 := by
    rw [← Nat.card_eq_fintype_card (α := F), ← card_pow_eq_self F hm, Nat.card_eq_fintype_card,
      Fintype.card_subtype, ← card_image_of_injective _ (algebraMap F K).injective]
    congr 1
    ext z
    simp only [hS, mem_filter, mem_univ, true_and, not_not, mem_image, Set.mem_range]
    constructor
    · rintro ⟨hz, c, rfl⟩
      exact ⟨c, (algebraMap F K).injective (by rw [map_pow, hz]), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by rw [← map_pow, hc], c, rfl⟩
  have hsplit := card_filter_add_card_filter_not (s := S)
    (fun z => z ∉ Set.range (algebraMap F K))
  rw [hBc, hSc, ← hA] at hsplit
  let f : K → F × F := fun z => (-(minpoly F z).coeff 1 / 2, (minpoly F z).coeff 0)
  have hmin (z : K) (hz : z ∉ Set.range (algebraMap F K)) : minpoly F z = quadratic (f z) := by
    have hint : IsIntegral F z := IsIntegral.of_finite F z
    have hd : (minpoly F z).natDegree ∣ 2 := hrank ▸ minpoly.degree_dvd hint
    have h1 : (minpoly F z).natDegree ≠ 1 := fun h => hz (minpoly.natDegree_eq_one_iff.mp h)
    have h3 : (minpoly F z).natDegree = 2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left h1
    have hl : (minpoly F z).coeff 2 = 1 := by
      have := (minpoly.monic hint).coeff_natDegree
      rwa [h3] at this
    rw [(minpoly F z).as_sum_range_C_mul_X_pow, h3]
    simp only [sum_range_succ, sum_range_zero, hl, f, quadratic, C_1, C_neg, pow_zero, pow_one,
      zero_add, mul_one, one_mul, mul_div_cancel₀ _ h2]
    ring
  have hirr {p : F × F} (hp : quadraticChar F (p.1 ^ 2 - p.2) = -1) :
      Irreducible (quadratic p) := by
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun c hc => ?_
    · rw [quadratic_natDegree]
      decide
    · refine quadraticChar_neg_one_iff_not_isSquare.mp hp ⟨c - p.1, ?_⟩
      have := (aeval_quadratic_eq_zero_iff (K := F) p c).mp (by rwa [coe_aeval_eq_eval])
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      rw [← this, sq]
  have hf := card_eq_sum_card_fiberwise (f := f) (s := A)
    (t := {p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = -1}) (by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.mp (mem_coe.mp hz)
      simp only [hS, mem_filter, mem_univ, true_and] at hz1
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_pairs.mpr ?_, ?_⟩)
      · rw [← hmin z hz2]
        exact minpoly.dvd F z ((aeval_pow_sub_X_eq_zero_iff m z).mpr hz1)
      · rw [quadraticChar_neg_one_iff_not_isSquare]
        rintro ⟨δ, hδ⟩
        have hr : (z - algebraMap F K (f z).1) ^ 2 = algebraMap F K ((f z).1 ^ 2 - (f z).2) :=
          (aeval_quadratic_eq_zero_iff (f z) z).mp (by rw [← hmin z hz2, minpoly.aeval])
        rw [hδ, map_mul, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at hr
        rcases hr with h | h
        · exact hz2 ⟨(f z).1 + δ, by rw [map_add]; linear_combination -h⟩
        · exact hz2 ⟨(f z).1 - δ, by rw [map_sub]; linear_combination -h⟩)
  have h2' : ∀ p ∈ ({p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = -1} : Finset (F × F)),
      #{z ∈ A | f z = p} = 2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    rw [mem_pairs] at hp1
    have hd0 : p.1 ^ 2 - p.2 ≠ 0 := fun h => by
      rw [h, quadraticChar_zero] at hp2
      exact absurd hp2 (by decide)
    obtain ⟨δ, hδ⟩ : IsSquare (algebraMap F K (p.1 ^ 2 - p.2)) := by
      have hcK : ringChar K ≠ 2 := fun h => h2K (by
        have := ringChar.Nat.cast_ringChar (R := K)
        rwa [h, Nat.cast_ofNat] at this)
      rw [FiniteField.isSquare_iff hcK ((_root_.map_ne_zero _).mpr hd0), ← Nat.card_eq_fintype_card,
        hK, ← map_pow, ← map_one (algebraMap F K)]
      congr 1
      have ho : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
      obtain ⟨t, ht⟩ : ∃ t, Fintype.card F = 2 * t + 1 := ⟨Fintype.card F / 2, by lia⟩
      have he : Fintype.card F ^ 2 / 2 = (Fintype.card F - 1) * (t + 1) := by
        rw [ht]
        have : (2 * t + 1) ^ 2 = 2 * (2 * t * (t + 1)) + 1 := by ring
        rw [this, Nat.add_sub_cancel]
        lia
      rw [he, pow_mul, FiniteField.pow_card_sub_one_eq_one _ hd0, one_pow]
    have hδ0 : δ ≠ 0 := fun h => (_root_.map_ne_zero (algebraMap F K)).mpr hd0
      (by rw [hδ, h, mul_zero])
    have hroot (z : K) : aeval z (quadratic p) = 0 ↔
        z = algebraMap F K p.1 + δ ∨ z = algebraMap F K p.1 - δ := by
      rw [aeval_quadratic_eq_zero_iff, hδ, ← sq, sq_eq_sq_iff_eq_or_eq_neg, sub_eq_iff_eq_add',
        sub_eq_iff_eq_add', ← sub_eq_add_neg]
    have hmem (z : K) : z ∈ ({z ∈ A | f z = p} : Finset K) ↔ aeval z (quadratic p) = 0 := by
      constructor
      · intro hz
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        rw [← hz2, ← hmin z (mem_filter.mp hz1).2, minpoly.aeval]
      · intro hz
        have hm' := minpoly.eq_of_irreducible_of_monic (hirr hp2) hz (quadratic_monic p)
        have hnr : z ∉ Set.range (algebraMap F K) := by
          rintro ⟨c, rfl⟩
          rw [aeval_algebraMap_apply, map_eq_zero, coe_aeval_eq_eval] at hz
          have hdeg := degree_eq_one_of_irreducible_of_root (hirr hp2) hz
          rw [degree_eq_natDegree (quadratic_monic p).ne_zero, quadratic_natDegree] at hdeg
          exact absurd hdeg (by decide)
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hnr⟩, ?_⟩
        · simp only [hS, mem_filter, mem_univ, true_and]
          rw [← aeval_pow_sub_X_eq_zero_iff (F := F)]
          exact aeval_eq_zero_of_dvd_aeval_eq_zero hp1 hz
        · have hq : quadratic (f z) = quadratic p := by rw [← hmin z hnr, hm']
          have h0 := congrArg (fun q : F[X] => q.coeff 0) hq
          have h1 := congrArg (fun q : F[X] => q.coeff 1) hq
          simp only [quadratic, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
            at h0 h1
          norm_num at h0 h1
          exact Prod.ext (h1.resolve_right h2) h0
    have hne : algebraMap F K p.1 + δ ≠ algebraMap F K p.1 - δ := fun h =>
      mul_ne_zero h2K hδ0 (by linear_combination h)
    rw [← card_pair hne]
    congr 1
    ext z
    rw [hmem, hroot, mem_insert, mem_singleton]
  rw [sum_congr rfl h2', sum_const, smul_eq_mul] at hf
  lia

theorem two_mul_card_irreducible (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    2 * #{p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = -1} +
      (m - 1).gcd (Fintype.card F - 1) = (m - 1).gcd (Fintype.card F ^ 2 - 1) := by
  obtain ⟨p₀, hp₀⟩ := CharP.exists F
  have : Fact p₀.Prime := ⟨CharP.char_is_prime F p₀⟩
  have := Fintype.ofFinite (FiniteField.Extension F p₀ 2)
  refine two_mul_card_irreducible_of_extension (FiniteField.Extension F p₀ 2) ?_
    (FiniteField.finrank_extension F p₀ 2) h2 hm
  rw [FiniteField.natCard_extension F p₀ 2, Nat.card_eq_fintype_card]

theorem card_double {m : ℕ} (hm : 2 ≤ m) :
    #{p ∈ pairs F m | p.1 ^ 2 = p.2} =
      if ((m - 1 : ℕ) : F) = 0 then (m - 1).gcd (Fintype.card F - 1) else 0 := by
  classical
  have hdvd (a : F) : quadratic (a, a ^ 2) ∣ X ^ m - X ↔
      a ^ m = a ∧ (m : F) * a ^ (m - 1) = 1 := by
    have hq : quadratic (a, a ^ 2) = (X - C a) ^ 2 := by
      rw [quadratic_eq_mul (p := (a, a ^ 2)) (r := a) (s := a) (by ring) (by ring), sq]
    have hne : (X ^ m - X : F[X]) ≠ 0 := by
      intro h
      have := congrArg (fun q : F[X] => q.coeff 1) h
      simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_zero] at this
      rw [ite_eq_right (by lia)] at this
      norm_num at this
    rw [hq, ← le_rootMultiplicity_iff hne, ← Nat.lt_iff_add_one_le,
      one_lt_rootMultiplicity_iff_isRoot hne]
    simp only [IsRoot.def, derivative_sub, derivative_X_pow, derivative_X, eval_sub, eval_mul,
      eval_pow, eval_X, eval_one, eval_C, sub_eq_zero]
  have hiff (a : F) : (a ^ m = a ∧ (m : F) * a ^ (m - 1) = 1) ↔
      ((m - 1 : ℕ) : F) = 0 ∧ a ^ m = a ∧ a ≠ 0 := by
    have hcast : (m : F) = ((m - 1 : ℕ) : F) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by lia)]
    constructor
    · rintro ⟨h1, h3⟩
      have ha : a ≠ 0 := by
        rintro rfl
        rw [zero_pow (by lia), mul_zero] at h3
        exact zero_ne_one h3
      have h4 : a ^ (m - 1) = 1 := by
        refine mul_right_cancel₀ ha ?_
        rw [← pow_succ, one_mul, show m - 1 + 1 = m by lia, h1]
      rw [h4, mul_one, hcast] at h3
      exact ⟨by linear_combination h3, h1, ha⟩
    · rintro ⟨h0, h1, ha⟩
      have h4 : a ^ (m - 1) = 1 := by
        refine mul_right_cancel₀ ha ?_
        rw [← pow_succ, one_mul, show m - 1 + 1 = m by lia, h1]
      exact ⟨h1, by rw [h4, hcast, h0, zero_add, mul_one]⟩
  have himg : ({p ∈ pairs F m | p.1 ^ 2 = p.2} : Finset (F × F)) =
      ({a | ((m - 1 : ℕ) : F) = 0 ∧ a ^ m = a ∧ a ≠ 0} : Finset F).image fun a => (a, a ^ 2) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_pairs, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨a, (hiff a).mp ((hdvd a).mp h), rfl, rfl⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      exact ⟨(hdvd c).mpr ((hiff c).mpr hc), rfl⟩
  rw [himg, card_image_of_injective _ fun a c h => congrArg Prod.fst h]
  split_ifs with h0
  · have hc := card_pow_eq_self F hm
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    have he : ({a | ((m - 1 : ℕ) : F) = 0 ∧ a ^ m = a ∧ a ≠ 0} : Finset F) =
        ({a | a ^ m = a} : Finset F).erase 0 := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_erase, h0]
      exact and_comm
    have hz : (0 : F) ∈ ({a | a ^ m = a} : Finset F) := by
      simp only [mem_filter, mem_univ, true_and]
      exact zero_pow (by lia)
    rw [he, card_erase_of_mem hz, hc, Nat.add_sub_cancel]
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun a _ h => h0 h.1

end Quadratics

end PotentCount

namespace Tower

open PotentCount

open scoped Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [StarRing F] [TrivialStar F]

/-- Over a finite field with `q` elements and `2 ≠ 0`, at level `n ≥ 2` and for `m ≥ 2`, twice the
number of solutions of `x ^ m = x`, with `g = gcd (m - 1) (q - 1)`, `G = gcd (m - 1) (q ^ 2 - 1)`,
`A = q ^ (2 ^ n - 2)` and `B = q ^ (2 ^ (n - 1) - 1)`. -/
theorem two_mul_card_leftPow_eq_self (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (hm : 2 ≤ m) {g G : ℕ} (hg : g = (m - 1).gcd (Fintype.card F - 1))
    (hG : G = (m - 1).gcd (Fintype.card F ^ 2 - 1)) {A B : ℤ}
    (hA : A = (Fintype.card F : ℤ) ^ (2 ^ n - 2))
    (hB : B = (Fintype.card F : ℤ) ^ (2 ^ (n - 1) - 1)) :
    2 * (Nat.card {x : Tower F n // leftPow x m = x} : ℤ) =
      2 * (g + 1) + g * (g + 1) * (A + B) + (G - g) * (A - B) +
        2 * if ((m - 1 : ℕ) : F) = 0 then g * (A - 1) else 0 := by
  classical
  have h0 : (Nat.card {c : F // c ^ m = c} : ℤ) = g + 1 := by
    rw [card_pow_eq_self F hm, Nat.card_eq_fintype_card, ← hg, Nat.cast_add_one]
  have h1 := two_mul_card_split h2 hm
  have h3 := two_mul_card_irreducible h2 hm
  have h4 := card_double (F := F) hm
  rw [← hg] at h1 h3 h4
  rw [← hG] at h3
  have hsum : ∑ p ∈ pairs F m, (A + B * quadraticChar F (p.1 ^ 2 - p.2) -
      if p.1 ^ 2 = p.2 then 1 else 0) =
        #{p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = 1} * (A + B) +
        #{p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = -1} * (A - B) +
        #{p ∈ pairs F m | p.1 ^ 2 = p.2} * (A - 1) := by
    simp only [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hd : p.1 ^ 2 = p.2
    · simp [hd]
    · rcases quadraticChar_dichotomy (sub_ne_zero.mpr hd) with h | h
      · simp [hd, h]
      · simp [hd, h, ← sub_eq_add_neg]
  rw [card_leftPow_eq_self h2 hn m, h0, ← hA, ← hB]
  have hset : (Finset.univ.filter fun p : F × F =>
      (Polynomial.X ^ 2 - Polynomial.C (2 * p.1) * Polynomial.X + Polynomial.C p.2 :
        Polynomial F) ∣ Polynomial.X ^ m - Polynomial.X) = pairs F m := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pairs, quadratic]
  rw [hset, hsum, h4]
  have h1' : 2 * (#{p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = 1} : ℤ) = g * (g + 1) := by
    exact_mod_cast h1
  have h3' : 2 * (#{p ∈ pairs F m | quadraticChar F (p.1 ^ 2 - p.2) = -1} : ℤ) = G - g := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h3
  split_ifs
  · linear_combination (A + B) * h1' + (A - B) * h3'
  · push_cast
    linear_combination (A + B) * h1' + (A - B) * h3'

end Tower

end CayleyDickson
