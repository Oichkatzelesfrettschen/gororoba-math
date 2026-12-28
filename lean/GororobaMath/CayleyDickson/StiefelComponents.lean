/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.CofactorIrreducible
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Components of the Stiefel zero divisors

The Stiefel zero divisors of level `n` are the complex zeros of the ideal `(Q, f_n)`: `Q` is the
sum of squares and `f_n = cofactorPolynomial (n - 1)`. This module proves that the zero set is
reducible for `n ≥ 6`, and names one component. Components appear in two forms: as minimal primes
over `(Q, f_n)`, and, over `ℂ`, as closed sets through the Nullstellensatz.

In split coordinates `f_n` is even in the newest coordinate `z_s`, and its constant coefficient is
a multiple of `a · b = Q|_{z_s = 0}`. So `f_n = Q a + z_s² g`, first over a field with a square
root of `-1`. The polynomial `Q|_{z_s = 0}` is monic in any second variable, and division by it
brings `a` and `g` down to integer coefficients. Hence `(Q, f_n) ≤ (Q, z_s)`. The larger ideal is
prime because `a · b` is. A prime strictly between would give `(Q, z_s)` height at least 3, against
the bound 2 of Krull's height theorem. The point `e_s + i e_1` is a zero of `(Q, f_n)` with
`z_s = 1`, so another component passes through it.

## Main results

* `Tower.exists_cofactorPolynomial_eq`: `f_n = Q a + z_s² g` over `ℤ`, for every `n ≥ 4`.
* `Tower.newestIdeal_mem_minimalPrimes`: `(Q, z_s)` is a minimal prime over `(Q, f_n)` over every
  field of characteristic zero, for every `n ≥ 6`.
* `Tower.exists_two_minimalPrimes`: over an algebraically closed field of characteristic zero with
  `ι² = -1`, a second minimal prime vanishes at `e_s + ι e_1`, for every `n ≥ 6`.
* `Tower.height_of_mem_minimalPrimes_stiefelIdeal`: every minimal prime over `(Q, f_n)` has height
  2, for every `n ≥ 6`.
* `Tower.mem_stiefelZeroDivisorSet_iff`: for every `n ≥ 4` the complex zeros of the ideal are the
  coordinate vectors of the real Stiefel zero divisors.
* `Tower.stiefelZeroDivisorSet_eq_union`: for every `n ≥ 6` the Stiefel zero divisors are the union
  of `{Q = z_s = 0}` and a second closed set, and neither contains the other;
  `Tower.vanishingIdeal_newestSet` gives the irreducibility of the first.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

open MvPolynomial

/-- The newest index `2 ^ k` of level `k + 1`. -/
def newestIndex (k : ℕ) : NonzeroIndex (k + 1) :=
  ⟨BitVec.cons true 0#k, fun h => by simpa using congrArg BitVec.msb h⟩

section Decomposition

variable {K : Type u} [Field K] [CharZero K] {k : ℕ}

omit [CharZero K] in
theorem toSplit_newest (ι : K) : toSplit ι (X (newestIndex k)) = Polynomial.X := by
  rw [toSplit, aeval_X, splitGeneric, newestIndex, splitVector_cons_zero]
  rfl

/-- The substitution of the split coordinates is invertible. -/
theorem toSplit_surjective {ι : K} (hι : ι * ι = -1) :
    Function.Surjective (toSplit ι : MvPolynomial (NonzeroIndex (k + 1)) K →ₐ[K] _) := by
  have hne : ∀ (s : Bool) (i : NonzeroIndex k), BitVec.cons s i.1 ≠ 0#(k + 1) := fun s i h =>
    i.2 (by simpa using congrArg (BitVec.setWidth k) h)
  have hX : ∀ (s : Bool) (i : NonzeroIndex k), toSplit ι (X ⟨BitVec.cons s i.1, hne s i⟩) =
      splitGeneric ι (BitVec.cons s i.1) := fun s i => by rw [toSplit, aeval_X]
  have h2 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  have hl : ∀ i : NonzeroIndex k, toSplit ι (X ⟨_, hne false i⟩ + C ι * X ⟨_, hne true i⟩) =
      Polynomial.C (X (Sum.inl i)) := by
    intro i
    refine ext_evalSplit fun a b t => ?_
    rw [_root_.map_add, _root_.map_mul, hX, hX, _root_.map_add, _root_.map_mul,
      evalSplit_splitGeneric, evalSplit_splitGeneric, splitVector_cons, splitVector_cons,
      evalSplit_C, evalPair_inl, algHom_C, AlgHom.commutes]
    simp only [Bool.false_eq_true, ite_false, ite_true, smul_eq_mul, Algebra.algebraMap_self_apply]
    linear_combination a i * h2 - (2 : K)⁻¹ * (a i - b i) * hι
  have hr : ∀ i : NonzeroIndex k, toSplit ι (X ⟨_, hne false i⟩ - C ι * X ⟨_, hne true i⟩) =
      Polynomial.C (X (Sum.inr i)) := by
    intro i
    refine ext_evalSplit fun a b t => ?_
    rw [_root_.map_sub, _root_.map_mul, hX, hX, _root_.map_sub, _root_.map_mul,
      evalSplit_splitGeneric, evalSplit_splitGeneric, splitVector_cons, splitVector_cons,
      evalSplit_C, evalPair_inr, algHom_C, AlgHom.commutes]
    simp only [Bool.false_eq_true, ite_false, ite_true, smul_eq_mul, Algebra.algebraMap_self_apply]
    linear_combination b i * h2 + (2 : K)⁻¹ * (a i - b i) * hι
  have hC : ∀ r : SplitRing K k, ∃ f, toSplit ι f = Polynomial.C r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => exact ⟨C c, by rw [algHom_C]; rfl⟩
    | add p q hp hq =>
      obtain ⟨f, hf⟩ := hp
      obtain ⟨g, hg⟩ := hq
      exact ⟨f + g, by rw [_root_.map_add, hf, hg, _root_.map_add]⟩
    | mul_X p i hp =>
      obtain ⟨f, hf⟩ := hp
      rcases i with i | i
      · obtain ⟨g, hg⟩ : ∃ g, toSplit ι g = Polynomial.C (X (Sum.inl i)) := ⟨_, hl i⟩
        exact ⟨f * g, by rw [_root_.map_mul, hf, hg, _root_.map_mul]⟩
      · obtain ⟨g, hg⟩ : ∃ g, toSplit ι g = Polynomial.C (X (Sum.inr i)) := ⟨_, hr i⟩
        exact ⟨f * g, by rw [_root_.map_mul, hf, hg, _root_.map_mul]⟩
  intro P
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨f + g, by rw [_root_.map_add, hf, hg]⟩
  | monomial n r =>
    obtain ⟨f, hf⟩ := hC r
    exact ⟨f * X (newestIndex k) ^ n, by
      rw [_root_.map_mul, hf, _root_.map_pow, toSplit_newest, Polynomial.C_mul_X_pow_eq_monomial]⟩

/-- The split polynomial is even in the newest coordinate. -/
theorem negEquiv_splitCofactor {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k) :
    negEquiv K k (splitCofactor ι (show 2 ≤ k + 1 by omega)) = splitCofactor ι (by omega) := by
  rcases splitCofactor_neg hι (show 2 ≤ k + 1 by omega) with h | h
  · exact h
  · have h1 := congrArg (fun P : Polynomial (SplitRing K k) => P.coeff 0) h
    simp only [coeff_zero_negEquiv, Polynomial.coeff_neg] at h1
    have hf := cofactorOver_ne_zero (K := K) hk
    have h2 : splitDot K k * (splitLeft (cofactorOver K k hk) * splitRight (cofactorOver K k hk)) ≠
        0 := mul_ne_zero (splitDot_ne_zero (by omega)) fun h =>
      not_splitDot_dvd hk hf hf (h ▸ dvd_zero _)
    rcases splitCofactor_coeff_zero hι hk with h3 | h3
    · exact absurd (h3.symm.trans (self_eq_neg.1 h1)) h2
    · exact absurd (neg_eq_zero.1 (h3.symm.trans (self_eq_neg.1 h1))) h2

/-- For every level `n = k + 2 ≥ 4` the cofactor polynomial is `Q a + z_s² g`, with `Q` the sum of
squares and `z_s` the newest coordinate. -/
theorem exists_cofactorOver_eq {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k) :
    ∃ a g : MvPolynomial (NonzeroIndex (k + 1)) K, cofactorOver K (k + 1) (by omega) =
      normOver K (k + 1) * a + X (newestIndex k) ^ 2 * g := by
  set F := splitCofactor ι (show 2 ≤ k + 1 by omega) with hF
  obtain ⟨r, hr⟩ : ∃ r, F.coeff 0 = splitDot K k * r := by
    rcases splitCofactor_coeff_zero hι hk with h | h
    · exact ⟨_, h⟩
    · exact ⟨-(splitLeft (cofactorOver K k hk) * splitRight (cofactorOver K k hk)), by
        rw [h, mul_neg]⟩
  have h1 : F.coeff 1 = 0 := by
    have h2 := congrArg (fun P : Polynomial (SplitRing K k) => P.coeff 1)
      (negEquiv_splitCofactor hι hk)
    have h6 : (F.comp (-Polynomial.X)).coeff 1 = -F.coeff 1 := by
      rw [show (-Polynomial.X : Polynomial (SplitRing K k)) = Polynomial.C (-1) * Polynomial.X by
        rw [_root_.map_neg, _root_.map_one]
        ring, Polynomial.comp_C_mul_X_coeff]
      ring
    simp only [negEquiv_apply, ← hF] at h2
    exact self_eq_neg.1 (h2.symm.trans h6)
  obtain ⟨G, hG⟩ : Polynomial.X ^ 2 ∣ F - Polynomial.C (F.coeff 0) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · simp
    · simp [h1]
  obtain ⟨a, ha⟩ := toSplit_surjective hι (Polynomial.C r)
  obtain ⟨g, hg⟩ := toSplit_surjective hι (G - Polynomial.C r)
  refine ⟨a, g, toSplit_injective two_ne_zero hι ?_⟩
  rw [toSplit_cofactorOver, _root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_pow,
    toSplit_normOver two_ne_zero hι, toSplit_newest, ha, hg, ← hF, splitNorm]
  have h3 : Polynomial.C (F.coeff 0) = Polynomial.C (splitDot K k) * Polynomial.C r := by
    rw [hr, _root_.map_mul]
  linear_combination hG + h3

end Decomposition

section Descent

variable {R S σ : Type*} [CommRing R] [CommRing S] [DecidableEq σ]

/-- A polynomial as a polynomial in one chosen variable. -/
noncomputable def isolate (R : Type*) [CommRing R] (s : σ) :
    MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {b // b ≠ s} R) :=
  (renameEquiv R (Equiv.optionSubtypeNe s).symm).trans (optionEquivLeft R {b // b ≠ s})

theorem isolate_X_self (s : σ) : isolate R s (X s) = Polynomial.X := by
  simp [isolate]

theorem isolate_X_of_ne (s : σ) (b : {b // b ≠ s}) :
    isolate R s (X b.1) = Polynomial.C (X b) := by
  simp [isolate, Equiv.optionSubtypeNe_symm_of_ne b.2]

theorem isolate_map (φ : R →+* S) (s : σ) (f : MvPolynomial σ R) :
    isolate S s (MvPolynomial.map φ f) =
      (isolate R s f).map (MvPolynomial.map φ : MvPolynomial {b // b ≠ s} R →+* _) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [isolate, optionEquivLeft_C]
  | add p q hp hq => simp only [_root_.map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, hp, Polynomial.map_mul, map_X]
    congr 1
    by_cases hi : i = s
    · subst hi
      rw [isolate_X_self, isolate_X_self, Polynomial.map_X]
    · rw [isolate_X_of_ne s ⟨i, hi⟩, isolate_X_of_ne s ⟨i, hi⟩, Polynomial.map_C, map_X]

theorem isolate_sum_sq [Fintype σ] (s : σ) : isolate R s (∑ b, X b ^ 2) =
    Polynomial.X ^ 2 + Polynomial.C (∑ b : {b // b ≠ s}, X b ^ 2) := by
  rw [← (Equiv.optionSubtypeNe s).sum_comp, Fintype.sum_option, _root_.map_add, _root_.map_sum,
    _root_.map_sum]
  simp only [_root_.map_pow, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, isolate_X_self,
    isolate_X_of_ne]

/-- Divisibility by a sum of squares descends along an injective coefficient map. -/
theorem sum_sq_dvd_of_map [Fintype σ] [Nonempty σ] {φ : R →+* S} (hφ : Function.Injective φ)
    {f : MvPolynomial σ R} (h : (∑ b, X b ^ 2) ∣ MvPolynomial.map φ f) : (∑ b, X b ^ 2) ∣ f := by
  obtain ⟨s⟩ := ‹Nonempty σ›
  have h1 : MvPolynomial.map φ (∑ b : σ, X b ^ 2) = ∑ b, X b ^ 2 := by simp
  have h2 := _root_.map_dvd (isolate S s) h
  rw [← h1, isolate_map, isolate_map] at h2
  have h3 : (isolate R s (∑ b, X b ^ 2)).Monic := by
    rw [isolate_sum_sq]
    exact Polynomial.monic_X_pow_add_C _ two_ne_zero
  have h4 := (Polynomial.map_dvd_map _ (MvPolynomial.map_injective φ hφ) h3).1 h2
  have h5 := _root_.map_dvd (isolate R s).symm h4
  rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h5

/-- Membership in the ideal of the sum of squares and the square of one variable descends along an
injective coefficient map. -/
theorem exists_sum_sq_add_sq_of_map [Fintype σ] [Nontrivial σ] {φ : R →+* S}
    (hφ : Function.Injective φ)
    (s : σ) {f : MvPolynomial σ R} {a g : MvPolynomial σ S}
    (h : MvPolynomial.map φ f = (∑ b, X b ^ 2) * a + X s ^ 2 * g) :
    ∃ a g : MvPolynomial σ R, f = (∑ b, X b ^ 2) * a + X s ^ 2 * g := by
  obtain ⟨t, ht⟩ := exists_ne s
  have _ : Nonempty {b // b ≠ s} := ⟨⟨t, ht⟩⟩
  set F := isolate R s f with hF
  have key : ∀ d < 2, ∃ u, F.coeff d = (∑ b : {b // b ≠ s}, X b ^ 2) * u := by
    intro d hd
    refine sum_sq_dvd_of_map hφ ⟨(isolate S s a).coeff d, ?_⟩
    have h1 := congrArg (fun P => (isolate S s P).coeff d) h
    simp only [isolate_map, _root_.map_add, _root_.map_mul, _root_.map_pow, isolate_X_self,
      isolate_sum_sq, Polynomial.coeff_map] at h1
    rw [hF]
    refine h1.trans ?_
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', ite_eq_right (by omega),
      ite_eq_right (by omega), zero_add, add_zero]
  obtain ⟨u, hu⟩ := key 0 (by norm_num)
  obtain ⟨v, hv⟩ := key 1 (by norm_num)
  obtain ⟨G, hG⟩ : Polynomial.X ^ 2 ∣ F - Polynomial.C (F.coeff 0) -
      Polynomial.C (F.coeff 1) * Polynomial.X := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · simp
    · simp [Polynomial.coeff_C]
  let A := Polynomial.C u + Polynomial.C v * Polynomial.X
  refine ⟨(isolate R s).symm A, (isolate R s).symm (G - A), (isolate R s).injective ?_⟩
  rw [_root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_pow, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply, isolate_X_self, isolate_sum_sq, ← hF]
  rw [hu, hv, _root_.map_mul, _root_.map_mul] at hG
  linear_combination hG

/-- For every level `n = k + 2 ≥ 4` the integer cofactor polynomial is `Q a + z_s² g` with integer
polynomials `a` and `g`. -/
theorem exists_cofactorPolynomial_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ a g : MvPolynomial (NonzeroIndex (k + 1)) ℤ, cofactorPolynomial (k + 1) (by omega) =
      normPolynomial (k + 1) * a + X (newestIndex k) ^ 2 * g := by
  obtain ⟨a, g, h⟩ := exists_cofactorOver_eq (K := ℂ) Complex.I_mul_I hk
  have hne : BitVec.cons false 1#k ≠ 0#(k + 1) := fun h =>
    one_index_ne_zero (show 1 ≤ k by omega) (by simpa using congrArg (BitVec.setWidth k) h)
  have _ : Nontrivial (NonzeroIndex (k + 1)) := ⟨newestIndex k, ⟨_, hne⟩, fun h => by
    simpa [newestIndex] using congrArg (fun b : NonzeroIndex (k + 1) => b.1.msb) h⟩
  exact exists_sum_sq_add_sq_of_map (RingHom.injective_int (Int.castRingHom ℂ)) (newestIndex k) h

end Descent

section Components

variable {K : Type u} [Field K] [CharZero K] {k : ℕ}

/-- The ideal of the sum of squares and the cofactor polynomial of level `k + 1`. From level 4 on
its complex zeros are the Stiefel zero divisors (`mem_stiefelZeroDivisorSet_iff`). -/
noncomputable def stiefelIdeal (K : Type u) [Field K] (k : ℕ) (hk : 2 ≤ k) :
    Ideal (MvPolynomial (NonzeroIndex k) K) :=
  Ideal.span {normOver K k, cofactorOver K k hk}

/-- The ideal of the hyperplane section `Q = z_s = 0` by the newest coordinate. -/
noncomputable def newestIdeal (K : Type u) [Field K] (k : ℕ) :
    Ideal (MvPolynomial (NonzeroIndex (k + 1)) K) :=
  Ideal.span {normOver K (k + 1), X (newestIndex k)}

/-- A polynomial lies in the ideal of the sum of squares and one variable exactly when its part
without that variable is a multiple of the sum of the other squares. -/
theorem mem_span_sum_sq_X_iff {R σ : Type*} [CommRing R] [DecidableEq σ] [Fintype σ] (s : σ)
    {f : MvPolynomial σ R} : f ∈ Ideal.span {∑ b, X b ^ 2, X s} ↔
      (∑ b : {b // b ≠ s}, X b ^ 2) ∣ (isolate R s f).coeff 0 := by
  constructor
  · intro h
    obtain ⟨a, g, rfl⟩ := Ideal.mem_span_pair.1 h
    refine ⟨(isolate R s a).coeff 0, ?_⟩
    rw [_root_.map_add, _root_.map_mul, _root_.map_mul, isolate_X_self, isolate_sum_sq,
      Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      Polynomial.coeff_X_zero, mul_zero, add_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_pow, ite_eq_right (by norm_num), zero_add, mul_comm]
  · rintro ⟨u, hu⟩
    obtain ⟨G, hG⟩ : Polynomial.X ∣ isolate R s f - Polynomial.C ((isolate R s f).coeff 0) := by
      rw [Polynomial.X_dvd_iff]
      simp
    refine Ideal.mem_span_pair.2 ⟨(isolate R s).symm (Polynomial.C u),
      (isolate R s).symm (G - Polynomial.X * Polynomial.C u), (isolate R s).injective ?_⟩
    rw [_root_.map_add, _root_.map_mul, _root_.map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, isolate_X_self, isolate_sum_sq]
    rw [hu, _root_.map_mul] at hG
    linear_combination -hG

theorem nontrivial_nonzeroIndex (hk : 1 ≤ k) : Nontrivial (NonzeroIndex (k + 1)) := by
  have hne : BitVec.cons false 1#k ≠ 0#(k + 1) := fun h =>
    one_index_ne_zero hk (by simpa using congrArg (BitVec.setWidth k) h)
  exact ⟨newestIndex k, ⟨_, hne⟩, fun h => by
    simpa [newestIndex] using congrArg (fun b : NonzeroIndex (k + 1) => b.1.msb) h⟩

omit [CharZero K] in
/-- The ideal `(Q, z_s)` descends along an extension of fields. -/
theorem newestIdeal_eq_comap_map {L : Type*} [Field L] (φ : K →+* L) (hk : 1 ≤ k) :
    newestIdeal K k = (newestIdeal L k).comap (MvPolynomial.map φ) := by
  have _ := nontrivial_nonzeroIndex hk
  obtain ⟨t, ht⟩ := exists_ne (newestIndex k)
  have _ : Nonempty {b // b ≠ newestIndex k} := ⟨⟨t, ht⟩⟩
  ext f
  rw [Ideal.mem_comap, newestIdeal, newestIdeal, normOver, normOver, mem_span_sum_sq_X_iff,
    mem_span_sum_sq_X_iff, isolate_map, Polynomial.coeff_map]
  refine ⟨fun h => ?_, sum_sq_dvd_of_map φ.injective⟩
  simpa using _root_.map_dvd (MvPolynomial.map φ) h

theorem newestIdeal_eq_comap {ι : K} (hι : ι * ι = -1) :
    newestIdeal K k = Ideal.comap
      ((Polynomial.constantCoeff : Polynomial (SplitRing K k) →+* _).comp
        (toSplit ι : MvPolynomial (NonzeroIndex (k + 1)) K →ₐ[K] _).toRingHom)
      (Ideal.span {splitDot K k}) := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun f hf => ?_
  · rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
      change _ ∣ (toSplit ι (normOver K (k + 1))).coeff 0
      rw [toSplit_normOver two_ne_zero hι]
      simp [splitNorm]
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      change (toSplit ι (X (newestIndex k))).coeff 0 ∈ _
      rw [toSplit_newest, Polynomial.coeff_X_zero]
      exact zero_mem _
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hf)
    have hr' : (toSplit ι f).coeff 0 = splitDot K k * r := hr
    obtain ⟨G, hG⟩ : Polynomial.X ∣ toSplit ι f - Polynomial.C ((toSplit ι f).coeff 0) := by
      rw [Polynomial.X_dvd_iff]
      simp
    obtain ⟨a, ha⟩ := toSplit_surjective hι (Polynomial.C r)
    obtain ⟨g, hg⟩ := toSplit_surjective hι (G - Polynomial.X * Polynomial.C r)
    refine Ideal.mem_span_pair.2 ⟨a, g, toSplit_injective two_ne_zero hι ?_⟩
    rw [_root_.map_add, _root_.map_mul, _root_.map_mul, toSplit_normOver two_ne_zero hι,
      toSplit_newest, ha, hg, splitNorm]
    have h3 : Polynomial.C ((toSplit ι f).coeff 0) =
        Polynomial.C (splitDot K k) * Polynomial.C r := by rw [hr', _root_.map_mul]
    linear_combination -hG - h3

/-- The ideal `(Q, z_s)` is prime from level 4 on, over every field of characteristic zero. -/
theorem isPrime_newestIdeal (hk : 2 ≤ k) : (newestIdeal K k).IsPrime := by
  let φ := algebraMap K (AlgebraicClosure K)
  have _ : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap φ.injective
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) (n := 2) (by norm_num)
  rw [sq] at hι
  have hp := prime_splitDot (K := AlgebraicClosure K) hk
  have _ : (Ideal.span {splitDot (AlgebraicClosure K) k}).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).2 hp
  rw [newestIdeal_eq_comap_map φ (by omega), newestIdeal_eq_comap hι]
  infer_instance

omit [CharZero K] in
/-- The Stiefel zero divisors contain `{Q = z_s = 0}`, over every field. -/
theorem stiefelIdeal_le_newestIdeal (hk : 2 ≤ k) :
    stiefelIdeal K (k + 1) (by omega) ≤ newestIdeal K k := by
  obtain ⟨a, g, h⟩ := exists_cofactorPolynomial_eq hk
  have hQ : MvPolynomial.map (Int.castRingHom K) (normPolynomial (k + 1)) = normOver K (k + 1) := by
    simp [normPolynomial, normOver]
  refine Ideal.span_le.2 ?_
  rintro _ (rfl | rfl)
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [cofactorOver, h, _root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_pow, map_X, hQ]
    exact Ideal.mem_span_pair.2 ⟨MvPolynomial.map (Int.castRingHom K) a,
      X (newestIndex k) * MvPolynomial.map (Int.castRingHom K) g, by ring⟩

theorem not_normOver_dvd_cofactorOver (hk : 5 ≤ k) :
    ¬ normOver K k ∣ cofactorOver K k (by omega) := by
  let φ := algebraMap K (AlgebraicClosure K)
  have _ : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap φ.injective
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) (n := 2) (by norm_num)
  rw [sq] at hι
  rintro ⟨w, hw⟩
  obtain ⟨z, hz, hf⟩ := exists_isotropic_regular hι hk
  refine hf ?_
  have h : cofactorOver (AlgebraicClosure K) k (by omega) =
      MvPolynomial.map φ (cofactorOver K k (by omega)) := by
    rw [cofactorOver, cofactorOver, MvPolynomial.map_map]
    exact congrArg (fun ψ => MvPolynomial.map ψ _) (RingHom.ext_int _ _)
  have hQ : aeval z (MvPolynomial.map φ (normOver K k)) = 0 := by
    rw [← hz]
    simp [normOver, sq]
  rw [h, hw, _root_.map_mul, _root_.map_mul, hQ, zero_mul]

/-- From level 6 on, `{Q = z_s = 0}` is an irreducible component of the Stiefel zero divisors. -/
theorem newestIdeal_mem_minimalPrimes (hk : 5 ≤ k + 1) :
    newestIdeal K k ∈ (stiefelIdeal K (k + 1) (by omega)).minimalPrimes := by
  have hprime : (newestIdeal K k).IsPrime := isPrime_newestIdeal (by omega)
  refine ⟨⟨hprime, stiefelIdeal_le_newestIdeal (by omega)⟩, fun q hq hqp => ?_⟩
  obtain ⟨hq1, hq2⟩ := hq
  by_contra hne
  have hlt : q < newestIdeal K k := lt_of_le_not_ge hqp hne
  have hQ := (irreducible_normOver_of_charZero (K := K) (show 3 ≤ k + 1 by omega)).prime
  have hQp : (Ideal.span {normOver K (k + 1)}).IsPrime :=
    (Ideal.span_singleton_prime hQ.ne_zero).2 hQ
  have h1 : Ideal.span {normOver K (k + 1)} < q := by
    refine lt_of_le_not_ge (Ideal.span_le.2 (Set.singleton_subset_iff.2
      (hq2 (Ideal.subset_span (Set.mem_insert _ _))))) fun h => ?_
    exact not_normOver_dvd_cofactorOver hk (Ideal.mem_span_singleton.1
      (h (hq2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))))
  have h0 : (⊥ : Ideal (MvPolynomial (NonzeroIndex (k + 1)) K)) <
      Ideal.span {normOver K (k + 1)} := by
    rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
    exact hQ.ne_zero
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime h0
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime h1
  have h4 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h5 : (newestIdeal K k).height ≤ 2 := by
    refine (Ideal.height_le_encard_of_mem_minimalPrimes_span
      (s := {normOver K (k + 1), X (newestIndex k)}) ?_).trans
      ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))
    exact ⟨⟨hprime, le_rfl⟩, fun q hq _ => hq.2⟩
  have h6 : (3 : ℕ∞) ≤ 2 := by
    calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal (MvPolynomial (NonzeroIndex (k + 1)) K)).height + 1 + 1 + 1 := by gcongr; simp
      _ ≤ 2 := by
        refine le_trans ?_ h5
        refine le_trans ?_ h4
        gcongr
        exact le_trans (by gcongr) h3
  exact absurd h6 (by decide)

/-- Every component has height 2, so codimension 2: the sum of squares and the cofactor polynomial
have no common factor. -/
theorem height_of_mem_minimalPrimes_stiefelIdeal (hk : 5 ≤ k)
    {p : Ideal (MvPolynomial (NonzeroIndex k) K)}
    (hp : p ∈ (stiefelIdeal K k (by omega)).minimalPrimes) : p.height = 2 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have _ : p.IsPrime := hp.1.1
  have hQ := (irreducible_normOver_of_charZero (K := K) (show 3 ≤ k + 1 by omega)).prime
  have hQp : (Ideal.span {normOver K (k + 1)}).IsPrime :=
    (Ideal.span_singleton_prime hQ.ne_zero).2 hQ
  refine le_antisymm ((Ideal.height_le_encard_of_mem_minimalPrimes_span hp).trans
    ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))) ?_
  have h1 : Ideal.span {normOver K (k + 1)} < p := by
    refine lt_of_le_not_ge (Ideal.span_le.2 (Set.singleton_subset_iff.2
      (hp.1.2 (Ideal.subset_span (Set.mem_insert _ _))))) fun h => ?_
    exact not_normOver_dvd_cofactorOver hk (Ideal.mem_span_singleton.1
      (h (hp.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))))
  have h0 : (⊥ : Ideal (MvPolynomial (NonzeroIndex (k + 1)) K)) <
      Ideal.span {normOver K (k + 1)} := by
    rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
    exact hQ.ne_zero
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime h0
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime h1
  calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ (⊥ : Ideal (MvPolynomial (NonzeroIndex (k + 1)) K)).height + 1 + 1 := by gcongr; simp
    _ ≤ p.height := le_trans (by gcongr) h3

/-- The coordinates of `e_s + ι e_1`. -/
noncomputable def twoTermPoint (k : ℕ) (ι : K) (m : NonzeroIndex (k + 1)) : K :=
  splitVector ι (firstPoint K k ι) (firstPoint K k ι) 1 m.1

omit [CharZero K] in
theorem twoTermPoint_newestIndex (ι : K) : twoTermPoint k ι (newestIndex k) = 1 := by
  rw [twoTermPoint, newestIndex, splitVector_cons_zero]
  rfl

/-- The point has the coordinate `1` at the newest index, `ι` at the index `1` and `0` elsewhere. -/
theorem twoTermPoint_eq (ι : K) (m : NonzeroIndex (k + 1)) : twoTermPoint k ι m =
    if m.1 = BitVec.cons true 0#k then 1 else if m.1 = BitVec.cons false 1#k then ι else 0 := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨s, i, rfl⟩ := exists_cons m
  have hne : ∀ (s' : Bool) (j : BitVec k), i ≠ j → BitVec.cons s i ≠ BitVec.cons s' j :=
    fun s' j h e => h (by simpa using congrArg (BitVec.setWidth k) e)
  rw [twoTermPoint]
  by_cases hi : i = 0#k
  · subst hi
    cases s
    · exact absurd (by simp) hm
    · rw [splitVector_cons_zero]
      simp only [ite_true]
  · rw [splitVector_cons ι _ _ 1 s ⟨i, hi⟩]
    simp only [hne true 0#k hi, ite_false, sub_self, smul_zero, firstPoint]
    by_cases h1 : i = 1#k
    · subst h1
      cases s
      · simp only [Bool.false_eq_true, ite_false, ite_true, smul_eq_mul]
        linear_combination ι * inv_mul_cancel₀ (two_ne_zero (α := K))
      · have h2 : BitVec.cons true 1#k ≠ BitVec.cons false 1#k := fun e => by
          simpa using congrArg BitVec.msb e
        simp only [h2, ite_true, ite_false]
    · simp only [hne false 1#k h1, h1, ite_false, add_zero, smul_zero, ite_self]

omit [CharZero K] in
theorem aeval_twoTermPoint (ι : K) (f : MvPolynomial (NonzeroIndex (k + 1)) K) :
    aeval (twoTermPoint k ι) f =
      evalSplit (firstPoint K k ι) (firstPoint K k ι) 1 (toSplit ι f) := by
  rw [evalSplit_toSplit, show twoTermPoint k ι = fun m : NonzeroIndex (k + 1) =>
    splitVector ι (firstPoint K k ι) (firstPoint K k ι) 1 m.1 from funext fun m => rfl]

theorem aeval_twoTermPoint_normOver {ι : K} (hι : ι * ι = -1) (hk : 1 ≤ k) :
    aeval (twoTermPoint k ι) (normOver K (k + 1)) = 0 := by
  rw [aeval_twoTermPoint, toSplit_normOver two_ne_zero hι, evalSplit_splitNorm,
    sum_firstPoint hk, hι]
  norm_num

/-- The two-term element `e_s + ι e_1` is a zero of the cofactor polynomial. -/
theorem aeval_twoTermPoint_cofactorOver [IsAlgClosed K] {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k) :
    aeval (twoTermPoint k ι) (cofactorOver K (k + 1) (by omega)) = 0 := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  rw [aeval_twoTermPoint, toSplit_cofactorOver]
  have hP := dvd_refl (splitCofactor ι (show 2 ≤ k + 1 by omega))
  obtain ⟨l, hl, hPl⟩ := exists_leadingCoeff_of_dvd _ hP
  obtain ⟨m0, hm0, -, he0⟩ := exists_roots_of_dvd _ hP hl hPl 0 0
  obtain ⟨m, hm, hr, -⟩ := exists_roots_of_dvd _ hP hl hPl (firstPoint K k ι) (firstPoint K k ι)
  have h0 : evalPair (0 : NonzeroIndex k → K) 0
      ((splitCofactor ι (show 2 ≤ k + 1 by omega)).coeff 0) = 0 := by
    rcases splitCofactor_coeff_zero hι (show 2 ≤ k by omega) with h | h <;>
      rw [h] <;> simp [evalPair_splitDot]
  rw [h0] at he0
  have h1 : m0 ≠ 0 := fun h => by
    rw [h, Multiset.map_zero, Multiset.prod_zero, mul_one] at he0
    exact hl he0.symm
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1
    (by rw [hm, ← hm0]; exact Multiset.card_pos.2 h1 : 0 < m.card)
  obtain ⟨h2, h3⟩ := hr x hx
  have h4 := sq_eq_of_splitValue_eq_zero hι _ (splitElement_firstPoint ι (by omega) ι) h3
  rw [hι, neg_neg] at h4
  rcases mul_self_eq_one_iff.1 h4 with rfl | rfl
  · exact h2
  · rw [← negEquiv_splitCofactor hι (by omega), evalSplit_negEquiv]
    exact h2

/-- From level 4 on, some minimal prime over the ideal vanishes at `e_s + ι e_1`, so it does not
contain the newest coordinate. -/
theorem exists_minimalPrimes_twoTermPoint [IsAlgClosed K] {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k) :
    ∃ p ∈ (stiefelIdeal K (k + 1) (by omega)).minimalPrimes,
      (∀ f ∈ p, aeval (twoTermPoint k ι) f = 0) ∧ X (newestIndex k) ∉ p := by
  let φ : MvPolynomial (NonzeroIndex (k + 1)) K →+* K :=
    (aeval (twoTermPoint k ι) : MvPolynomial (NonzeroIndex (k + 1)) K →ₐ[K] K).toRingHom
  have hle : stiefelIdeal K (k + 1) (by omega) ≤ RingHom.ker φ := by
    refine Ideal.span_le.2 ?_
    rintro _ (rfl | rfl)
    · exact aeval_twoTermPoint_normOver hι (by omega)
    · exact aeval_twoTermPoint_cofactorOver hι hk
  have _ : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨p, hp, hpφ⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨p, hp, fun f hf => hpφ hf, fun h => ?_⟩
  have h1 : aeval (twoTermPoint k ι) (X (newestIndex k) : MvPolynomial _ K) = 0 := hpφ h
  rw [aeval_X, twoTermPoint_newestIndex] at h1
  exact one_ne_zero h1

/-- From level 6 on, the ideal of the Stiefel zero divisors has two distinct minimal primes:
`(Q, z_s)`, and one that vanishes at `e_s + ι e_1`. -/
theorem exists_two_minimalPrimes [IsAlgClosed K] {ι : K} (hι : ι * ι = -1) (hk : 5 ≤ k + 1) :
    newestIdeal K k ∈ (stiefelIdeal K (k + 1) (by omega)).minimalPrimes ∧
      ∃ p ∈ (stiefelIdeal K (k + 1) (by omega)).minimalPrimes,
        (∀ f ∈ p, aeval (twoTermPoint k ι) f = 0) ∧ p ≠ newestIdeal K k := by
  obtain ⟨p, hp, hv, h⟩ := exists_minimalPrimes_twoTermPoint hι (show 2 ≤ k by omega)
  exact ⟨newestIdeal_mem_minimalPrimes hk, p, hp, hv, fun e => h (by
    rw [e]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

end Components

section Stiefel

variable {k : ℕ}

/-- The complex coordinate vectors of the Stiefel zero divisors are the zero set of the ideal. -/
theorem mem_stiefelZeroDivisorSet_iff (hk : 3 ≤ k) (z : NonzeroIndex k → ℂ) :
    z ∈ stiefelZeroDivisorSet k ↔ ∀ f ∈ stiefelIdeal ℂ k (by omega), aeval z f = 0 := by
  have h1 : aeval z (normOver ℂ k) = ∑ b, z b ^ 2 := by simp [normOver]
  rw [stiefelZeroDivisorSet_eq hk]
  constructor
  · rintro ⟨h2, h3⟩ f hf
    obtain ⟨a, g, rfl⟩ := Ideal.mem_span_pair.1 hf
    have h4 : aeval z (cofactorOver ℂ k (by omega)) = 0 := h3
    rw [_root_.map_add, _root_.map_mul, _root_.map_mul, h1, h2, h4, mul_zero, mul_zero, add_zero]
  · intro h
    exact ⟨h1.symm.trans (h _ (Ideal.subset_span (Set.mem_insert _ _))),
      h _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

/-- Every Stiefel element without a component along the newest units is a zero divisor. -/
theorem mem_stiefelZeroDivisorSet_of_newest_eq_zero (hk : 2 ≤ k) {z : NonzeroIndex (k + 1) → ℂ}
    (hz : ∑ b, z b ^ 2 = 0) (hs : z (newestIndex k) = 0) : z ∈ stiefelZeroDivisorSet (k + 1) := by
  rw [mem_stiefelZeroDivisorSet_iff (by omega)]
  intro f hf
  obtain ⟨a, g, rfl⟩ := Ideal.mem_span_pair.1
    (stiefelIdeal_le_newestIdeal (K := ℂ) hk hf)
  have h1 : aeval z (normOver ℂ (k + 1)) = 0 := by
    rw [← hz]
    simp [normOver]
  rw [_root_.map_add, _root_.map_mul, _root_.map_mul, h1, aeval_X, hs, mul_zero, mul_zero, add_zero]

/-- The quadric `{Q = z_s = 0}`: from level 4 on, the Stiefel zero divisors with vanishing newest
coordinate (`mem_stiefelZeroDivisorSet_of_newest_eq_zero`). -/
def newestSet (k : ℕ) : Set (NonzeroIndex (k + 1) → ℂ) :=
  {z | ∑ b, z b ^ 2 = 0 ∧ z (newestIndex k) = 0}

theorem zeroLocus_newestIdeal : zeroLocus ℂ (newestIdeal ℂ k) = newestSet k := by
  ext z
  rw [newestIdeal, zeroLocus_span]
  simp [newestSet, normOver]

/-- The polynomials that vanish on `{Q = z_s = 0}` form the prime ideal `(Q, z_s)`, so this set is
irreducible in the Zariski topology. -/
theorem vanishingIdeal_newestSet (hk : 2 ≤ k) :
    vanishingIdeal ℂ (newestSet k) = newestIdeal ℂ k := by
  rw [← zeroLocus_newestIdeal, vanishingIdeal_zeroLocus_eq_radical]
  exact (isPrime_newestIdeal hk).radical

/-- From level 6 on, the Stiefel zero divisors are reducible: they are the union of
`{Q = z_s = 0}` and a second closed set, and neither of the two contains the other. -/
theorem stiefelZeroDivisorSet_eq_union (hk : 5 ≤ k + 1) :
    ∃ I : Ideal (MvPolynomial (NonzeroIndex (k + 1)) ℂ),
      stiefelZeroDivisorSet (k + 1) = newestSet k ∪ zeroLocus ℂ I ∧
        ¬ newestSet k ⊆ zeroLocus ℂ I ∧ ¬ zeroLocus ℂ I ⊆ newestSet k := by
  classical
  set J := stiefelIdeal ℂ (k + 1) (by omega) with hJ
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ J
  have hmin := newestIdeal_mem_minimalPrimes (K := ℂ) hk
  let S := hfin.toFinset.erase (newestIdeal ℂ k)
  let I : Ideal (MvPolynomial (NonzeroIndex (k + 1)) ℂ) := S.inf id
  have hrad : J.radical = newestIdeal ℂ k ⊓ I := by
    rw [← Ideal.sInf_minimalPrimes, ← hfin.coe_toFinset, ← Finset.inf_id_eq_sInf,
      ← Finset.insert_erase (hfin.mem_toFinset.2 hmin), Finset.inf_insert]
    rfl
  have hset : stiefelZeroDivisorSet (k + 1) = newestSet k ∪ zeroLocus ℂ I := by
    rw [← zeroLocus_newestIdeal]
    ext z
    rw [mem_stiefelZeroDivisorSet_iff (by omega)]
    constructor
    · intro h
      by_contra hz
      rw [Set.mem_union, not_or, mem_zeroLocus_iff, mem_zeroLocus_iff] at hz
      push Not at hz
      obtain ⟨⟨f, hf, hf0⟩, g, hg, hg0⟩ := hz
      have h1 : f * g ∈ J.radical := by
        rw [hrad]
        exact ⟨Ideal.mul_mem_right _ _ hf, Ideal.mul_mem_left _ _ hg⟩
      obtain ⟨n, hn⟩ := h1
      have h2 := h _ hn
      rw [_root_.map_pow, _root_.map_mul] at h2
      exact pow_ne_zero n (mul_ne_zero hf0 hg0) h2
    · intro hz f hf
      have h1 : f ∈ newestIdeal ℂ k ⊓ I := hrad ▸ Ideal.le_radical hf
      exact hz.elim (fun h => h f h1.1) fun h => h f h1.2
  refine ⟨I, hset, fun h => ?_, fun h => ?_⟩
  · have h1 : I ≤ newestIdeal ℂ k := by
      rw [← vanishingIdeal_newestSet (by omega)]
      exact fun f hf z hz => h hz f hf
    obtain ⟨p, hp, hle⟩ := (isPrime_newestIdeal (K := ℂ) (show 2 ≤ k by omega)).inf_le'.1 h1
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    have hp' := hfin.mem_toFinset.1 hp
    exact hne (le_antisymm hle (hmin.2 hp'.1 hle))
  · have h1 : twoTermPoint k Complex.I ∈ stiefelZeroDivisorSet (k + 1) := by
      rw [mem_stiefelZeroDivisorSet_iff (by omega)]
      intro f hf
      obtain ⟨a, g, rfl⟩ := Ideal.mem_span_pair.1 hf
      rw [_root_.map_add, _root_.map_mul, _root_.map_mul,
        aeval_twoTermPoint_normOver Complex.I_mul_I (by omega),
        aeval_twoTermPoint_cofactorOver Complex.I_mul_I (by omega), mul_zero, mul_zero, add_zero]
    have h2 : twoTermPoint k Complex.I ∈ newestSet k := by
      rw [hset] at h1
      exact h1.elim id fun h3 => h h3
    have h3 := h2.2
    rw [twoTermPoint_newestIndex] at h3
    exact one_ne_zero h3

end Stiefel

end Tower

end CayleyDickson
