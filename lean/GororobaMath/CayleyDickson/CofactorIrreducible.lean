/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SplitCoordinates
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The cofactor polynomial is absolutely irreducible from level 6 on

TODO
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

open Matrix MvPolynomial

section Transport

variable {K : Type u} [Field K] {k : ℕ}

/-- Every vector without a coordinate at `0` has split coordinates. -/
theorem exists_splitVector_eq (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1) (z : BitVec (k + 1) → K)
    (hz : z 0#(k + 1) = 0) : ∃ a b t, splitVector ι a b t = z := by
  refine ⟨fun i => z (BitVec.cons false i.1) + ι * z (BitVec.cons true i.1),
    fun i => z (BitVec.cons false i.1) - ι * z (BitVec.cons true i.1),
    z (BitVec.cons true 0#k), funext fun m => ?_⟩
  obtain ⟨s, i, rfl⟩ := exists_cons m
  by_cases hi : i = 0#k
  · subst hi
    rw [splitVector_cons_zero]
    cases s
    · rw [show BitVec.cons false 0#k = 0#(k + 1) by simp, hz]
      rfl
    · rfl
  · refine (splitVector_cons ι _ _ _ s ⟨i, hi⟩).trans ?_
    cases s
    · simp only [Bool.false_eq_true, ite_false, smul_eq_mul]
      field_simp
      ring
    · simp only [ite_true, smul_eq_mul]
      rw [show -(2 : K)⁻¹ * ι * (z (BitVec.cons false i) + ι * z (BitVec.cons true i) -
        (z (BitVec.cons false i) - ι * z (BitVec.cons true i))) =
        -((2 : K)⁻¹ * 2) * (ι * ι) * z (BitVec.cons true i) by ring, hι, inv_mul_cancel₀ h2]
      ring

/-- The substitution of the split coordinates. -/
noncomputable def toSplit (ι : K) :
    MvPolynomial (NonzeroIndex (k + 1)) K →ₐ[K] Polynomial (SplitRing K k) :=
  aeval fun b => splitGeneric ι b.1

theorem evalSplit_toSplit (ι : K) (a b : NonzeroIndex k → K) (t : K)
    (f : MvPolynomial (NonzeroIndex (k + 1)) K) :
    evalSplit a b t (toSplit ι f) = aeval (fun m => splitVector ι a b t m.1) f := by
  rw [toSplit, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext m
  exact evalSplit_splitGeneric ι a b t m.1

theorem toSplit_injective [Infinite K] (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1) :
    Function.Injective (toSplit ι : MvPolynomial (NonzeroIndex (k + 1)) K →ₐ[K] _) := by
  intro f g h
  refine MvPolynomial.funext fun x => ?_
  obtain ⟨a, b, t, hz⟩ := exists_splitVector_eq h2 hι
    (fun m => if h : m ≠ 0#(k + 1) then x ⟨m, h⟩ else 0) (by simp)
  have h1 := congrArg (evalSplit a b t) h
  rw [evalSplit_toSplit, evalSplit_toSplit, hz] at h1
  have hx : (fun m : NonzeroIndex (k + 1) => if h : m.1 ≠ 0#(k + 1) then x ⟨m.1, h⟩ else 0) = x :=
    funext fun m => by simp [m.2]
  rw [hx] at h1
  simpa only [aeval_eq_eval] using h1

/-- A polynomial is irreducible when its image in split coordinates is. -/
theorem irreducible_of_toSplit [Infinite K] (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1)
    {f : MvPolynomial (NonzeroIndex (k + 1)) K} (h : Irreducible (toSplit ι f)) :
    Irreducible f := by
  have key : ∀ g : MvPolynomial (NonzeroIndex (k + 1)) K, IsUnit (toSplit ι g) → IsUnit g := by
    intro g hg
    obtain ⟨r, hr, h1⟩ := Polynomial.isUnit_iff.1 hg
    obtain ⟨u, hu, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hr
    have h3 : g = MvPolynomial.C u := toSplit_injective h2 hι (by
      rw [← h1, toSplit, aeval_C]
      rfl)
    rw [h3]
    exact hu.map _
  refine ⟨fun hf => h.not_isUnit (hf.map _), fun x y hxy => ?_⟩
  rcases h.isUnit_or_isUnit (by rw [hxy, _root_.map_mul]) with h1 | h1
  · exact Or.inl (key x h1)
  · exact Or.inr (key y h1)

theorem prime_rename_of_injective {σ τ : Type*} {g : σ → τ} (hg : Function.Injective g)
    {f : MvPolynomial σ K} (hf : Prime f) : Prime (rename g f) := by
  have h : rename g f = rename ((↑) : Set.range g → τ) (rename (Equiv.ofInjective g hg) f) := by
    rw [rename_rename]
    rfl
  rw [h, prime_rename_iff]
  exact (MulEquiv.prime_iff (renameEquiv K (Equiv.ofInjective g hg))).2 hf

theorem prime_leftPoly {f : MvPolynomial (NonzeroIndex k) K} (hf : Prime f) :
    Prime (leftPoly f) := prime_rename_of_injective Sum.inl_injective hf

theorem prime_rightPoly {f : MvPolynomial (NonzeroIndex k) K} (hf : Prime f) :
    Prime (rightPoly f) := prime_rename_of_injective Sum.inr_injective hf

/-- The bilinear form `a · b` is irreducible from level 2 on. -/
theorem prime_splitDot (hk : 2 ≤ k) : Prime (splitDot K k) := by
  have h : splitDot K k = sumSMulXSMulY (Finsupp.equivFunOnFinite.symm fun _ => (1 : K)) := by
    rw [splitDot, sumSMulXSMulY, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have hne : ∀ n : ℕ, 0 < n → n < 2 ^ k → BitVec.ofNat k n ≠ 0#k := fun n hn hk h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hk] at this
    omega
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  refine Irreducible.prime ?_
  rw [h]
  refine irreducible_sumSMulXSMulY _ ?_ fun r hr => ?_
  · refine ⟨⟨BitVec.ofNat k 1, hne 1 (by omega) (by omega)⟩, by simp,
      ⟨BitVec.ofNat k 2, hne 2 (by omega) (by omega)⟩, by simp, fun h => ?_⟩
    have := congrArg (fun i : NonzeroIndex k => i.1.toNat) h
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · exact isUnit_of_dvd_one (by simpa using hr ⟨BitVec.ofNat k 1, hne 1 (by omega) (by omega)⟩)

/-- The sum of squares `t² + a · b` is irreducible. -/
theorem irreducible_splitNorm (hk : 2 ≤ k) : Irreducible (splitNorm K k) := by
  have hp := prime_splitDot (K := K) hk
  have hP : (Ideal.span {splitDot K k}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hd : (splitNorm K k).natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ splitNorm_monic.isPrimitive
  · rw [splitNorm_monic.leadingCoeff, ← Ideal.eq_top_iff_one]
    exact hP.ne_top
  · intro n hn
    rw [Polynomial.degree_eq_natDegree splitNorm_monic.ne_zero, hd] at hn
    have : n < 2 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [splitNorm, Polynomial.coeff_X_pow]
  · rw [Polynomial.degree_eq_natDegree splitNorm_monic.ne_zero, hd]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    simp only [splitNorm, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero] at h
    norm_num at h
    rw [sq] at h
    exact hp.not_unit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hp.ne_zero).1 (by rwa [mul_one])))

/-- The sum of squares over a field. -/
noncomputable def normOver (K : Type u) [Field K] (k : ℕ) : MvPolynomial (NonzeroIndex k) K :=
  ∑ b, X b ^ 2

theorem toSplit_normOver [Infinite K] (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1) :
    toSplit ι (normOver K (k + 1)) = splitNorm K k := by
  refine ext_evalSplit fun a b t => ?_
  rw [evalSplit_toSplit, evalSplit_splitNorm, ← sum_splitVector_sq h2 hι a b t,
    sum_eq_zero_add_sum_nonzero, splitVector_zero, mul_zero, zero_add]
  simp [normOver, sq]

/-- The sum of squares is irreducible in at least 7 variables. -/
theorem irreducible_normOver [Infinite K] (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1)
    (hk : 2 ≤ k) : Irreducible (normOver K (k + 1)) :=
  irreducible_of_toSplit h2 hι (by rw [toSplit_normOver h2 hι]; exact irreducible_splitNorm hk)

theorem toSplit_cofactorOver [CharZero K] (ι : K) (hk : 2 ≤ k + 1) :
    toSplit ι (cofactorOver K (k + 1) hk) = splitCofactor ι hk := by
  rw [toSplit, cofactorOver, aeval_def, eval₂_map, splitCofactor, evalAt]
  congr 1
  exact RingHom.ext_int _ _

end Transport

section Factor

variable {A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B]
  [IsDomain B]

/-- A prime that divides the image of `F` divides the image of an irreducible factor of `F`. -/
theorem exists_irreducible_factor (χ : A →+* B) {π : B} (hπ : Prime π) {F : A} (hF : F ≠ 0)
    (h : π ∣ χ F) : ∃ P, Irreducible P ∧ P ∣ F ∧ π ∣ χ P := by
  obtain ⟨s, hs, hsF⟩ := WfDvdMonoid.exists_factors F hF
  have h1 : π ∣ (s.map χ).prod := by
    rw [← map_multiset_prod]
    exact h.trans (_root_.map_dvd χ hsF.symm.dvd)
  obtain ⟨P, hP, h2⟩ := hπ.exists_mem_multiset_map_dvd h1
  exact ⟨P, hs P hP, (Multiset.dvd_prod hP).trans hsF.dvd, h2⟩

/-- An irreducible factor whose image carries a simple prime of the image of `F` is preserved up to
units by every automorphism that preserves `F` up to units. -/
theorem associated_of_symmetry (χ : A →+* B) (τ : A ≃+* A) {π : B} (hπ : Prime π) {F P : A}
    (hP : Irreducible P) (hPF : P ∣ F) (hτ : Associated (τ F) F) (h1 : π ∣ χ P)
    (h2 : π ∣ χ (τ P)) (hs : ¬ π * π ∣ χ F) : Associated (τ P) P := by
  obtain ⟨G, rfl⟩ := hPF
  have h3 : Irreducible (τ P) := (MulEquiv.irreducible_iff τ).2 hP
  have h4 : τ P ∣ P * G := (Dvd.intro _ (_root_.map_mul τ P G).symm).trans hτ.dvd
  rcases h3.prime.dvd_or_dvd h4 with h5 | h5
  · exact h3.associated_of_dvd hP h5
  · refine absurd ?_ hs
    rw [_root_.map_mul]
    exact mul_dvd_mul h1 (h2.trans (_root_.map_dvd χ h5))

end Factor

end Tower

end CayleyDickson
