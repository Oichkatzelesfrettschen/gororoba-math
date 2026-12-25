/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SplitCoordinates
public import GororobaMath.CayleyDickson.StiefelEveryDimension
public import GororobaMath.CayleyDickson.StiefelSpectrumPoint
public import GororobaMath.CayleyDickson.StiefelZeroDivisorDimension
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The cofactor polynomial is absolutely irreducible from level 6 on

Let `f_n = cofactorPolynomial (n - 1)` be the integer polynomial of degree `2 ^ (n - 2) - 2` in
`2 ^ (n - 1) - 1` variables that vanishes at `z = p + i q` exactly when the doubly pure element
`mk p q ≠ 0` of level `n` is a zero divisor. At level 4 it is the sum of squares `Q`, at level 5 it
is `Q G`. This module proves that `f_n` is irreducible for every `n ≥ 6`, over `ℤ` and over every
field of characteristic zero, hence absolutely irreducible.

## Mechanism

In the split coordinates `(a, b, t)` of the variables of `f_(n+1)`, where `t` is the newest
coordinate, `f_(n+1)` is a polynomial in `t` over the ring of polynomials in `(a, b)`. Its constant
coefficient is `± (a · b) f_n(a) f_n(b)`, and the roots in `t` at a point are square roots of
eigenvalues of `L_w²` for `w` the element at `t = 0`. An irreducible factor `P` that carries the
prime `a · b` is preserved up to units by `t ↦ -t` and by the exchange of `a` and `b`. So the
primes of `f_n(a)` and `f_n(b)` fall to `P` or to its cofactor in pairs. A cofactor with a nonzero
constant as constant coefficient is a unit, because all roots vanish at `a = b = 0`. A factor `P`
with constant coefficient `c (a · b)` is `c (t² + a · b)`, the sum of squares, which does not
divide `f_(n+1)` from level 6 on. This settles the step from `f_n` irreducible to `f_(n+1)`
irreducible.

In the step to level 6 the polynomial `f_5 = Q G` has two primes, and the two mixed distributions
remain. They fail at one point with eigenvalues `0`, `-10`, `-20` (`StiefelSpectrumPoint`): the
square of the constant coefficient of a factor there, divided by the square of its value at `e_1`,
is a nonzero multiple of 9, while up to sign it is a product of these eigenvalues, `0` or prime to
3.

## Main results

* `Tower.irreducible_quarticOver`: `G` is irreducible over every algebraically closed field of
  characteristic zero.
* `Tower.irreducible_cofactorOver`: `f_n` is irreducible over every field of characteristic zero,
  for every `n ≥ 6`.
* `Tower.irreducible_cofactorPolynomial`: `f_n` is irreducible over `ℤ`, for every `n ≥ 6`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

open Matrix MvPolynomial

section Transport

variable {K : Type u} [Field K] {k : ℕ}

/-- The split coordinates of a vector without a coordinate at `0`. -/
theorem splitVector_coordinates (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1)
    (z : BitVec (k + 1) → K) (hz : z 0#(k + 1) = 0) :
    splitVector ι
      (fun i : NonzeroIndex k => z (BitVec.cons false i.1) + ι * z (BitVec.cons true i.1))
      (fun i => z (BitVec.cons false i.1) - ι * z (BitVec.cons true i.1))
      (z (BitVec.cons true 0#k)) = z := by
  funext m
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

/-- Every vector without a coordinate at `0` has split coordinates. -/
theorem exists_splitVector_eq (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1) (z : BitVec (k + 1) → K)
    (hz : z 0#(k + 1) = 0) : ∃ a b t, splitVector ι a b t = z :=
  ⟨_, _, _, splitVector_coordinates h2 hι z hz⟩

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

theorem prime_splitLeft {f : MvPolynomial (NonzeroIndex k) K} (hf : Prime f) :
    Prime (splitLeft f) := prime_rename_of_injective Sum.inl_injective hf

theorem prime_splitRight {f : MvPolynomial (NonzeroIndex k) K} (hf : Prime f) :
    Prime (splitRight f) := prime_rename_of_injective Sum.inr_injective hf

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
    simp only [splitNorm, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_zero] at h
    norm_num at h
    rw [sq] at h
    exact hp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hp.ne_zero).1 (by rwa [mul_one])))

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

theorem toSplit_cofactorOver (ι : K) (hk : 2 ≤ k + 1) :
    toSplit ι (cofactorOver K (k + 1) hk) = splitCofactor ι hk := by
  rw [toSplit, cofactorOver, aeval_def, eval₂_map, splitCofactor, evalAt]
  congr 1

end Transport

section Factor

variable {A B : Type*} [CommRing A] [UniqueFactorizationMonoid A] [CommRing B]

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
theorem associated_of_symmetry (χ : A →+* B) (τ : A ≃+* A) {π : B} {F P : A}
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

section Points

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {k : ℕ}

omit [IsAlgClosed K] in
/-- An eigenvalue of the square of left multiplication determines the squares of the roots. -/
theorem sq_eq_of_splitValue_eq_zero [StarRing K] [TrivialStar K] {ι : K} (hι : ι * ι = -1)
    (hk : 2 ≤ k + 1) {a b : NonzeroIndex k → K} {s : K}
    (hs : ∀ v : Tower K (k + 1), splitElement ι a b 0 * (splitElement ι a b 0 * v) = s • v) {t : K}
    (ht : splitValue ι hk a b t = 0) : t * t = s := by
  obtain ⟨v, hv, h⟩ := exists_eigenvector_of_splitValue_eq_zero two_ne_zero hι hk a b t ht
  rw [hs] at h
  exact (smul_left_injective K hv h).symm

omit [CharZero K] [IsAlgClosed K] in
theorem splitElement_zero (ι : K) [StarRing K] :
    splitElement ι (0 : NonzeroIndex k → K) 0 0 = 0 := by
  have h : splitVector ι (0 : NonzeroIndex k → K) 0 0 = fun _ => 0 := by
    funext m
    unfold splitVector
    split_ifs <;> simp
  rw [splitElement, h]
  exact (basis K (k + 1)).ext_elem fun m => by
    rw [repr_ofVector, _root_.map_zero]
    rfl

/-- A divisor of the cofactor polynomial with a unit as constant coefficient is a unit. -/
theorem isUnit_of_isUnit_coeff_zero {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k + 1)
    {P : Polynomial (SplitRing K k)} (hP : P ∣ splitCofactor ι hk) (h : IsUnit (P.coeff 0)) :
    IsUnit P := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  obtain ⟨l, hl, hPl⟩ := exists_leadingCoeff_of_dvd hk hP
  obtain ⟨m, hm, hr, he⟩ := exists_roots_of_dvd hk hP hl hPl 0 0
  have h0 : ∀ x ∈ m, x = 0 := fun x hx => mul_self_eq_zero.1
    (sq_eq_of_splitValue_eq_zero hι hk (s := 0) (fun v => by
      rw [splitElement_zero, zero_mul, zero_smul]) (hr x hx).2)
  have h1 : m = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have h2 : (m.map fun x => -x).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨x, hx, by rw [h0 x hx, neg_zero]⟩)
    rw [h2, mul_zero] at he
    exact (h.map (evalPair (0 : NonzeroIndex k → K) 0)).ne_zero he
  rw [h1, Multiset.card_zero] at hm
  rw [Polynomial.eq_C_of_natDegree_eq_zero hm.symm]
  exact h.map _

/-- The coordinates of a multiple of the first basis element. -/
noncomputable def firstPoint (K : Type u) [Field K] (k : ℕ) (β : K) (i : NonzeroIndex k) : K :=
  if i.1 = 1#k then β else 0

omit [CharZero K] [IsAlgClosed K] in
theorem e_mul_e_mul_self [StarRing K] [TrivialStar K] {c : BitVec k} (hc : c ≠ 0#k)
    (v : Tower K k) : e K k c * (e K k c * v) = -v := by
  refine (basis K k).ext_elem fun r => ?_
  have h := negSign_xor_right k c r
  rw [decide_eq_true hc, Bool.true_xor] at h
  rw [repr_e_mul, repr_e_mul, xor_xor_cancel_left, h, _root_.map_neg, _root_.neg_apply]
  cases negSign k c r <;> simp

omit [IsAlgClosed K] in
theorem splitElement_firstPoint [StarRing K] [TrivialStar K] (ι : K) (hk : 1 ≤ k) (β : K)
    (v : Tower K (k + 1)) :
    splitElement ι (firstPoint K k β) (firstPoint K k β) 0 *
      (splitElement ι (firstPoint K k β) (firstPoint K k β) 0 * v) = (-(β * β)) • v := by
  have hc : BitVec.cons false 1#k ≠ 0#(k + 1) := fun h =>
    one_index_ne_zero hk (by simpa using congrArg (BitVec.setWidth k) h)
  have h : splitElement ι (firstPoint K k β) (firstPoint K k β) 0 =
      β • e K (k + 1) (BitVec.cons false 1#k) := by
    refine (basis K (k + 1)).ext_elem fun m => ?_
    rw [splitElement, repr_ofVector, _root_.map_smul, _root_.smul_apply, repr_e]
    obtain ⟨s, i, rfl⟩ := exists_cons m
    by_cases hi : i = 0#k
    · subst hi
      rw [splitVector_cons_zero]
      have : BitVec.cons false 1#k ≠ BitVec.cons s 0#k := fun h =>
        one_index_ne_zero hk (by simpa using congrArg (BitVec.setWidth k) h)
      simp [this]
    · refine (splitVector_cons ι _ _ _ s ⟨i, hi⟩).trans ?_
      by_cases h1 : i = 1#k
      · subst h1
        cases s
        · simp only [firstPoint, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul, mul_one]
          rw [← two_mul, inv_mul_cancel_left₀ two_ne_zero]
        · have : BitVec.cons false 1#k ≠ BitVec.cons true 1#k := fun h => by
            have := congrArg BitVec.msb h
            rw [BitVec.msb_cons, BitVec.msb_cons] at this
            exact Bool.false_ne_true this
          simp [firstPoint, this]
      · have : BitVec.cons false 1#k ≠ BitVec.cons s i := fun h =>
          h1 (by simpa using (congrArg (BitVec.setWidth k) h).symm)
        simp [firstPoint, h1, this]
  rw [h, smul_mul_assoc', smul_mul_assoc', mul_smul_comm', e_mul_e_mul_self hc, smul_smul,
    smul_neg, neg_smul]

omit [CharZero K] [IsAlgClosed K] in
theorem prod_neg_sq {m : Multiset K} {s : K} (h : ∀ x ∈ m, x * x = s) :
    (m.map fun x => -x).prod ^ 2 = s ^ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_pow,
      ih fun y hy => h y (Multiset.mem_cons_of_mem hy), neg_sq, sq,
      h x (Multiset.mem_cons_self x m), pow_succ, mul_comm]

/-- An even divisor whose constant coefficient is a constant times `g`, where `g` takes the value
`β²` at the multiple `β` of the first basis element, is a constant times `t² + g`. -/
theorem eq_of_dvd_splitCofactor {ι : K} (hι : ι * ι = -1) (hk : 1 ≤ k)
    {P : Polynomial (SplitRing K k)} (hP : P ∣ splitCofactor ι (show 2 ≤ k + 1 by omega))
    (hn : Associated (negEquiv K k P) P) {g : SplitRing K k} {c : K} (hc : c ≠ 0)
    (h0 : P.coeff 0 = g * MvPolynomial.C c)
    (hg : ∀ β : K, evalPair (firstPoint K k β) (firstPoint K k β) g = β * β) :
    ∃ l : K, l ≠ 0 ∧ P = Polynomial.C (MvPolynomial.C l) * (Polynomial.X ^ 2 + Polynomial.C g) := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  obtain ⟨l, hl, hPl⟩ := exists_leadingCoeff_of_dvd _ hP
  have key : ∀ β : K, ∃ m : Multiset K, m.card = P.natDegree ∧
      (∀ x ∈ m, evalSplit (firstPoint K k β) (firstPoint K k β) x P = 0 ∧ x * x = -(β * β)) ∧
      β * β * c = l * (m.map fun x => -x).prod := by
    intro β
    obtain ⟨m, hm, hr, he⟩ := exists_roots_of_dvd _ hP hl hPl (firstPoint K k β) (firstPoint K k β)
    refine ⟨m, hm, fun x hx => ⟨(hr x hx).1, sq_eq_of_splitValue_eq_zero hι _
      (splitElement_firstPoint ι hk β) (hr x hx).2⟩, ?_⟩
    rw [← he, h0, _root_.map_mul, hg]
    simp [evalPair]
  have hN : P.natDegree = 2 := by
    obtain ⟨m1, hm1, hr1, he1⟩ := key 1
    obtain ⟨m2, hm2, hr2, he2⟩ := key 2
    have h1 := prod_neg_sq fun x hx => (hr1 x hx).2
    have h2 := prod_neg_sq fun x hx => (hr2 x hx).2
    rw [hm1] at h1
    rw [hm2] at h2
    have h3 : c ^ 2 = l ^ 2 * (-1) ^ P.natDegree := by
      rw [show (-1 : K) = -(1 * 1) by ring, ← h1, ← mul_pow, ← he1]
      ring
    have h4 : 16 * c ^ 2 = l ^ 2 * ((-1) ^ P.natDegree * 4 ^ P.natDegree) := by
      rw [← mul_pow (-1 : K), show (-1 : K) * 4 = -(2 * 2) by ring, ← h2, ← mul_pow, ← he2]
      ring
    have h5 : (4 : K) ^ P.natDegree = 4 ^ 2 := by
      refine mul_left_cancel₀ (pow_ne_zero 2 hc) ?_
      rw [show c ^ 2 * (4 : K) ^ 2 = 16 * c ^ 2 by ring, h4, h3]
      ring
    have h6 : (4 : ℕ) ^ P.natDegree = 4 ^ 2 := by exact_mod_cast h5
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 4) h6
  have hP0 : P.coeff 0 ≠ 0 := by
    intro h
    have h1 := congrArg (evalPair (firstPoint K k 1) (firstPoint K k 1)) h
    rw [h0, _root_.map_mul, hg, _root_.map_zero] at h1
    simp [evalPair, hc] at h1
  have h1 : P.coeff 1 = 0 := by
    obtain ⟨u, hu⟩ := hn
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
    rw [← hr] at hu
    have h2 := congrArg (fun S : Polynomial (SplitRing K k) => S.coeff 0) hu
    simp only [Polynomial.coeff_mul_C, coeff_zero_negEquiv] at h2
    have h3 : r = 1 := mul_left_cancel₀ hP0 (h2.trans (mul_one _).symm)
    rw [h3, _root_.map_one, mul_one, negEquiv_apply] at hu
    have h4 := congrArg (fun S : Polynomial (SplitRing K k) => S.coeff 1) hu
    have h6 : (P.comp (-Polynomial.X)).coeff 1 = -P.coeff 1 := by
      rw [show (-Polynomial.X : Polynomial (SplitRing K k)) = Polynomial.C (-1) * Polynomial.X by
        rw [_root_.map_neg, _root_.map_one]
        ring, Polynomial.comp_C_mul_X_coeff]
      ring
    exact self_eq_neg.1 (h4.symm.trans h6)
  have h2 : P.coeff 2 = MvPolynomial.C l := by rw [← hPl, Polynomial.leadingCoeff, hN]
  have h3 := Polynomial.eq_quadratic_of_degree_le_two (p := P)
    (Polynomial.degree_le_of_natDegree_le hN.le)
  rw [h2, h1, h0, _root_.map_zero, zero_mul, add_zero] at h3
  have hcl : c = l := by
    obtain ⟨m, hm, hr, -⟩ := key 1
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hm, hN]; norm_num : 0 < m.card)
    obtain ⟨h4, h5⟩ := hr x hx
    rw [h3] at h4
    simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, evalSplit_C, evalSplit_X, hg] at h4
    have h6 : ∀ y : K, evalPair (firstPoint K k 1) (firstPoint K k 1) (MvPolynomial.C y) = y :=
      fun y => by simp [evalPair]
    rw [h6, h6, sq, h5] at h4
    linear_combination h4
  refine ⟨l, hl, ?_⟩
  rw [h3, hcl, _root_.map_mul]
  ring

/-- The number is `0` or an integer prime to `3`. -/
def PrimeToThree (z : K) : Prop := z = 0 ∨ ∃ n : ℤ, z = n ∧ ¬ (3 : ℤ) ∣ n

omit [CharZero K] [IsAlgClosed K] in
/-- The numbers that are `0` or an integer prime to `3` are closed under multiplication. -/
theorem PrimeToThree.mul {y z : K} (hy : PrimeToThree y) (hz : PrimeToThree z) :
    PrimeToThree (y * z) := by
  rcases hy with rfl | ⟨n, rfl, hn⟩
  · exact Or.inl (zero_mul z)
  rcases hz with rfl | ⟨m, rfl, hm⟩
  · exact Or.inl (mul_zero _)
  · refine Or.inr ⟨n * m, by push_cast; rfl, fun h => ?_⟩
    rcases Int.prime_three.dvd_or_dvd h with h | h
    · exact hn h
    · exact hm h

omit [CharZero K] [IsAlgClosed K] in
theorem primeToThree_prod_neg_sq {m : Multiset K} (h : ∀ x ∈ m, PrimeToThree (x * x)) :
    PrimeToThree ((m.map fun x => -x).prod ^ 2) := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inr ⟨1, by simp, by norm_num⟩
  | cons x m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_pow, neg_sq, sq x]
    exact (h x (Multiset.mem_cons_self x m)).mul
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

/-- No divisor of the cofactor polynomial has the constant coefficient `c g` when `g` is `1` at the
first basis element and a nonzero multiple of `3` at a point whose eigenvalues are prime to `3`. -/
theorem false_of_dvd_splitCofactor {ι : K} (hι : ι * ι = -1) (hk : 1 ≤ k)
    {P : Polynomial (SplitRing K k)} (hP : P ∣ splitCofactor ι (show 2 ≤ k + 1 by omega))
    {g : SplitRing K k} {c : K} (h0 : P.coeff 0 = g * MvPolynomial.C c)
    (hg : evalPair (firstPoint K k 1) (firstPoint K k 1) g = 1) {a b : NonzeroIndex k → K} {n : ℤ}
    (hn : n ≠ 0) (hab : evalPair a b g = (3 * n : ℤ))
    (hr : ∀ x, splitValue ι (show 2 ≤ k + 1 by omega) a b x = 0 → PrimeToThree (x * x)) :
    False := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  obtain ⟨l, hl, hPl⟩ := exists_leadingCoeff_of_dvd _ hP
  obtain ⟨m1, hm1, hr1, he1⟩ :=
    exists_roots_of_dvd _ hP hl hPl (firstPoint K k 1) (firstPoint K k 1)
  obtain ⟨m2, hm2, hr2, he2⟩ := exists_roots_of_dvd _ hP hl hPl a b
  have hC : ∀ a b : NonzeroIndex k → K, evalPair a b (MvPolynomial.C c) = c :=
    fun a b => by simp [evalPair]
  have h1 := prod_neg_sq fun x hx => sq_eq_of_splitValue_eq_zero hι _
    (splitElement_firstPoint ι hk 1) (hr1 x hx).2
  have h2 := primeToThree_prod_neg_sq fun x hx => hr x (hr2 x hx).2
  rw [h0, _root_.map_mul, hg, hC, one_mul] at he1
  rw [h0, _root_.map_mul, hab, hC] at he2
  have h3 : (m2.map fun x => -x).prod ^ 2 = ((3 * (3 * n ^ 2 * (-1) ^ m1.card) : ℤ) : K) := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hl) ?_
    rw [← mul_pow, ← he2, mul_pow, he1, mul_pow, h1]
    push_cast
    ring
  rw [h3] at h2
  have h4 : (3 * (3 * n ^ 2 * (-1) ^ m1.card) : ℤ) ≠ 0 := by
    simp [hn]
  rcases h2 with h2 | ⟨j, h2, hj⟩
  · exact h4 (by exact_mod_cast h2)
  · exact hj ⟨_, (by exact_mod_cast h2.symm)⟩

end Points

section LevelFive

variable {K : Type u} [Field K] [CharZero K] {k : ℕ}

omit [CharZero K] in
theorem cofactorOver_three : cofactorOver K 3 (by norm_num) = normOver K 3 := by
  rw [cofactorOver, cofactorPolynomial_three, normPolynomial, normOver, _root_.map_sum]
  simp

/-- The factor `G` of the cofactor polynomial of level 5 over a field. -/
noncomputable def quarticOver (K : Type u) [Field K] : MvPolynomial (NonzeroIndex 4) K :=
  MvPolynomial.map (Int.castRingHom K)
    (PfaffianSixteen.gv fun n => genericVector 4 (BitVec.ofNat 4 n))

theorem sum_range_fifteen {M : Type*} [AddCommMonoid M] (g : BitVec 4 → M) :
    ∑ n ∈ Finset.range 15, g (BitVec.ofNat 4 (n + 1)) = ∑ b : NonzeroIndex 4, g b.1 := by
  refine Finset.sum_bij (fun n hn => (⟨BitVec.ofNat 4 (n + 1), fun h => ?_⟩ : NonzeroIndex 4))
    (fun _ _ => Finset.mem_univ _) (fun m hm n hn h => ?_) (fun b _ => ?_) fun _ _ => rfl
  · have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := Finset.mem_range.1 hn
      omega)] at h1
    omega
  · have h1 := congrArg (fun b : NonzeroIndex 4 => b.1.toNat) h
    have hm1 := Finset.mem_range.1 hm
    have hn1 := Finset.mem_range.1 hn
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · have h1 : b.1.toNat ≠ 0 := fun h => b.2 (BitVec.eq_of_toNat_eq (by simpa using h))
    have h2 := b.1.isLt
    refine ⟨b.1.toNat - 1, Finset.mem_range.2 (by omega), Subtype.ext (BitVec.eq_of_toNat_eq ?_)⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

omit [CharZero K] in
theorem cofactorOver_four :
    cofactorOver K 4 (by norm_num) = normOver K 4 * quarticOver K := by
  rw [cofactorOver, cofactorPolynomial_four, _root_.map_mul, quarticOver]
  congr 1
  rw [PfaffianSixteen.qv, sum_range_fifteen fun b => genericVector 4 b * genericVector 4 b,
    normOver, _root_.map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [genericVector_of_ne b.2, _root_.map_mul, map_X, sq]

omit [CharZero K] in
theorem aeval_quarticOver (z : BitVec 4 → K) (hz : z 0#4 = 0) :
    aeval (fun m : NonzeroIndex 4 => z m.1) (quarticOver K) =
      PfaffianSixteen.gv fun n => z (BitVec.ofNat 4 n) := by
  let φ : MvPolynomial (NonzeroIndex 4) ℤ →+* K :=
    ((aeval fun m => z m.1 : MvPolynomial (NonzeroIndex 4) K →ₐ[K] K) :
      MvPolynomial (NonzeroIndex 4) K →+* K).comp (MvPolynomial.map (Int.castRingHom K))
  refine (map_gv φ _).trans (congrArg _ (funext fun n => ?_))
  by_cases hn : BitVec.ofNat 4 n = 0#4
  · rw [hn, genericVector_zero, _root_.map_zero, hz]
  · rw [genericVector_of_ne hn]
    simp [φ]

omit [CharZero K] in
theorem evalSplit_quartic (ι : K) (a b : NonzeroIndex 3 → K) (t : K) :
    evalSplit a b t (toSplit ι (quarticOver K)) =
      PfaffianSixteen.gv fun n => splitVector ι a b t (BitVec.ofNat 4 n) := by
  rw [evalSplit_toSplit]
  exact aeval_quarticOver _ (splitVector_zero ι a b t)

theorem splitNorm_mul_quartic (ι : K) (hι : ι * ι = -1) :
    splitNorm K 3 * toSplit ι (quarticOver K) = splitCofactor ι (show 2 ≤ 3 + 1 by norm_num) := by
  rw [← toSplit_normOver two_ne_zero hι, ← _root_.map_mul, ← cofactorOver_four,
    toSplit_cofactorOver]

theorem quartic_coeff_zero {ι : K} (hι : ι * ι = -1) :
    (toSplit ι (quarticOver K)).coeff 0 = splitLeft (normOver K 3) * splitRight (normOver K 3) ∨
      (toSplit ι (quarticOver K)).coeff 0 =
        -(splitLeft (normOver K 3) * splitRight (normOver K 3)) := by
  have h := splitCofactor_coeff_zero hι (k := 3) (by norm_num)
  rw [← splitNorm_mul_quartic ι hι, Polynomial.mul_coeff_zero, cofactorOver_three] at h
  have h0 : (splitNorm K 3).coeff 0 = splitDot K 3 := by
    simp [splitNorm]
  have hD := splitDot_ne_zero (K := K) (k := 3) (by norm_num)
  rw [h0] at h
  rcases h with h | h
  · exact Or.inl (mul_left_cancel₀ hD h)
  · exact Or.inr (mul_left_cancel₀ hD (by rw [h, mul_neg]))

theorem negEquiv_quartic {ι : K} (hι : ι * ι = -1) :
    Associated (negEquiv K 3 (toSplit ι (quarticOver K))) (toSplit ι (quarticOver K)) := by
  have h0 : negEquiv K 3 (splitNorm K 3) = splitNorm K 3 :=
    ext_evalSplit fun a b t => by
      rw [evalSplit_negEquiv, evalSplit_splitNorm, evalSplit_splitNorm, neg_sq]
  have h := splitCofactor_neg hι (k := 3) (by norm_num)
  rw [← splitNorm_mul_quartic ι hι, _root_.map_mul, h0] at h
  rcases h with h | h
  · rw [mul_left_cancel₀ splitNorm_ne_zero h]
  · have h1 : splitNorm K 3 * (negEquiv K 3 (toSplit ι (quarticOver K)) +
        toSplit ι (quarticOver K)) = 0 := by linear_combination h
    have h2 := (mul_eq_zero.1 h1).resolve_left splitNorm_ne_zero
    refine ⟨-1, ?_⟩
    rw [Units.val_neg, Units.val_one]
    linear_combination -h2

omit [CharZero K] in
theorem evalPair_left_normOver (a b : NonzeroIndex k → K) :
    evalPair a b (splitLeft (normOver K k)) = ∑ i, a i * a i := by
  rw [evalPair_splitLeft, normOver, _root_.map_sum]
  simp [sq]

omit [CharZero K] in
theorem evalPair_right_normOver (a b : NonzeroIndex k → K) :
    evalPair a b (splitRight (normOver K k)) = ∑ i, b i * b i := by
  rw [evalPair_splitRight, normOver, _root_.map_sum]
  simp [sq]

/-- The split coordinates `a = p + ι q` of an integer vector. -/
def leftPoint (ι : K) (c : BitVec (k + 1) → ℤ) (i : NonzeroIndex k) : K :=
  (c (BitVec.cons false i.1) : K) + ι * (c (BitVec.cons true i.1) : K)

/-- The split coordinates `b = p - ι q` of an integer vector. -/
def rightPoint (ι : K) (c : BitVec (k + 1) → ℤ) (i : NonzeroIndex k) : K :=
  (c (BitVec.cons false i.1) : K) - ι * (c (BitVec.cons true i.1) : K)

theorem splitVector_points {ι : K} (hι : ι * ι = -1) (c : BitVec (k + 1) → ℤ) (t : K) :
    splitVector ι (leftPoint ι c) (rightPoint ι c) t = fun m =>
      if m = 0#(k + 1) then 0 else if m = BitVec.cons true 0#k then t else (c m : K) := by
  have hc : ∀ (s : Bool) (i : BitVec k), i ≠ 0#k → ∀ s', BitVec.cons s i ≠ BitVec.cons s' 0#k :=
    fun s i hi s' h => hi (by simpa using congrArg (BitVec.setWidth k) h)
  have h0 : (0#(k + 1)) = BitVec.cons false 0#k := by simp
  have h1 : BitVec.cons true 0#k ≠ BitVec.cons false 0#k := fun h => by
    simpa using congrArg BitVec.msb h
  refine Eq.trans ?_ (splitVector_coordinates two_ne_zero hι (fun m =>
    if m = 0#(k + 1) then 0 else if m = BitVec.cons true 0#k then t else (c m : K)) (by simp))
  congr 1
  · funext i
    simp only [h0, hc _ _ i.2, ite_false, leftPoint]
  · funext i
    simp only [h0, hc _ _ i.2, ite_false, rightPoint]
  · simp only [h0, h1, ite_false, ite_true]

omit [CharZero K] in
theorem sum_leftPoint_sq {ι : K} (hι : ι * ι = -1) (c : BitVec (k + 1) → ℤ) :
    ∑ i, leftPoint ι c i * leftPoint ι c i =
      ((∑ i : NonzeroIndex k, (c (BitVec.cons false i.1) * c (BitVec.cons false i.1) -
        c (BitVec.cons true i.1) * c (BitVec.cons true i.1)) : ℤ) : K) +
      2 * ι * ((∑ i : NonzeroIndex k,
        c (BitVec.cons false i.1) * c (BitVec.cons true i.1) : ℤ) : K) := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leftPoint]
  linear_combination (c (BitVec.cons true i.1) : K) * c (BitVec.cons true i.1) * hι

omit [CharZero K] in
theorem sum_rightPoint_sq {ι : K} (hι : ι * ι = -1) (c : BitVec (k + 1) → ℤ) :
    ∑ i, rightPoint ι c i * rightPoint ι c i =
      ((∑ i : NonzeroIndex k, (c (BitVec.cons false i.1) * c (BitVec.cons false i.1) -
        c (BitVec.cons true i.1) * c (BitVec.cons true i.1)) : ℤ) : K) -
      2 * ι * ((∑ i : NonzeroIndex k,
        c (BitVec.cons false i.1) * c (BitVec.cons true i.1) : ℤ) : K) := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rightPoint]
  linear_combination (c (BitVec.cons true i.1) : K) * c (BitVec.cons true i.1) * hι

omit [CharZero K] in
theorem sum_leftPoint_mul_rightPoint {ι : K} (hι : ι * ι = -1) (c : BitVec (k + 1) → ℤ) :
    ∑ i, leftPoint ι c i * rightPoint ι c i =
      ((∑ i : NonzeroIndex k, (c (BitVec.cons false i.1) * c (BitVec.cons false i.1) +
        c (BitVec.cons true i.1) * c (BitVec.cons true i.1)) : ℤ) : K) := by
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leftPoint, rightPoint]
  linear_combination -(c (BitVec.cons true i.1) : K) * c (BitVec.cons true i.1) * hι

omit [CharZero K] in
theorem sum_ite_index {c : BitVec k} (hc : c ≠ 0#k) (x : K) :
    ∑ i : NonzeroIndex k, (if i.1 = c then x else 0) = x := by
  rw [Finset.sum_eq_single (⟨c, hc⟩ : NonzeroIndex k) (fun i _ hi => ite_eq_right fun h =>
    hi (Subtype.ext h)) fun h => absurd (Finset.mem_univ _) h]
  simp

omit [CharZero K] in
theorem sum_firstPoint (hk : 1 ≤ k) (β : K) :
    ∑ i, firstPoint K k β i * firstPoint K k β i = β * β := by
  rw [Finset.sum_eq_single (⟨1#k, one_index_ne_zero hk⟩ : NonzeroIndex k)]
  · simp [firstPoint]
  · intro i _ hi
    have : i.1 ≠ 1#k := fun h => hi (Subtype.ext h)
    simp [firstPoint, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable [IsAlgClosed K]

/-- The quartic factor is irreducible. -/
theorem irreducible_quarticOver : Irreducible (quarticOver K) := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by norm_num)
  rw [sq] at hι
  refine irreducible_of_toSplit two_ne_zero hι ?_
  set F := toSplit ι (quarticOver K) with hF
  have hFd : F ∣ splitCofactor ι (show 2 ≤ 3 + 1 by norm_num) :=
    Dvd.intro_left _ (splitNorm_mul_quartic ι hι)
  have hn : Prime (normOver K 3) :=
    (irreducible_normOver two_ne_zero hι (k := 2) (by norm_num)).prime
  have hqa := prime_splitLeft hn
  have hqb := prime_splitRight hn
  have h0 := quartic_coeff_zero hι
  have hF0 : Associated (F.coeff 0) (splitLeft (normOver K 3) * splitRight (normOver K 3)) := by
    rcases h0 with h | h
    · rw [h]
    · rw [h]
      exact Associated.neg_left (Associated.refl _)
  have hFne : F ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at hF0
    exact mul_ne_zero hqa.ne_zero hqb.ne_zero (associated_zero_iff.1 hF0.symm)
  obtain ⟨P, hP, hPF, hPq⟩ := exists_irreducible_factor Polynomial.constantCoeff hqa hFne
    ((Dvd.intro _ rfl).trans hF0.symm.dvd)
  obtain ⟨G, hG⟩ := hPF
  obtain ⟨u, hu⟩ := hPq
  have hu' : P.coeff 0 = splitLeft (normOver K 3) * u := hu
  have h1 : Associated (splitLeft (normOver K 3) * (u * G.coeff 0))
      (splitLeft (normOver K 3) * splitRight (normOver K 3)) := by
    rw [← mul_assoc, ← hu', ← Polynomial.mul_coeff_zero, ← hG]
    exact hF0
  have h2 : Associated (u * G.coeff 0) (splitRight (normOver K 3)) :=
    Associated.of_mul_left h1 (Associated.refl _) hqa.ne_zero
  have hPF : P ∣ F := Dvd.intro _ hG.symm
  have hGF : G ∣ F := Dvd.intro_left _ hG.symm
  rcases (h2.symm.irreducible hqb.irreducible).isUnit_or_isUnit rfl with h3 | h3
  · obtain ⟨d, hc, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 h3
    have hab : ¬ splitLeft (normOver K 3) * splitLeft (normOver K 3) ∣ F.coeff 0 := by
      intro h
      have h4 := (mul_dvd_mul_iff_left hqa.ne_zero).1 (h.trans hF0.dvd)
      obtain ⟨w, hw⟩ := h4
      have h5 := congrArg (evalPair (0 : NonzeroIndex 3 → K) (firstPoint K 3 1)) hw
      rw [_root_.map_mul, evalPair_left_normOver, evalPair_right_normOver,
        sum_firstPoint (by norm_num)] at h5
      simp at h5
    obtain ⟨l, hl, hP2⟩ := eq_of_dvd_splitCofactor hι (by norm_num) (hPF.trans hFd)
      (associated_of_symmetry Polynomial.constantCoeff (negEquiv K 3 : _ ≃+* _) hP hPF
        (negEquiv_quartic hι) (Dvd.intro _ hu.symm) (by
          change _ ∣ (negEquiv K 3 P).coeff 0
          rw [coeff_zero_negEquiv]
          exact Dvd.intro _ hu.symm) hab) hc.ne_zero hu' fun β => by
          rw [evalPair_left_normOver, sum_firstPoint (by norm_num)]
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : K) (n := 2) (by norm_num)
    let c : BitVec 4 → ℤ := fun m => if m = 1#4 then 2 else if m = 10#4 then 1 else 0
    set a := leftPoint ι c
    set b := rightPoint ι c
    have ha : ∑ i, a i * a i = 3 := by
      rw [sum_leftPoint_sq hι, show ∑ i : NonzeroIndex 3, (c (BitVec.cons false i.1) *
        c (BitVec.cons false i.1) - c (BitVec.cons true i.1) * c (BitVec.cons true i.1)) = 3 by
          decide, show ∑ i : NonzeroIndex 3, c (BitVec.cons false i.1) *
            c (BitVec.cons true i.1) = 0 by decide]
      simp
    have h4 : evalSplit a b τ F = 0 := by
      rw [hG, _root_.map_mul, hP2]
      simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, evalSplit_C, evalSplit_X,
        evalPair_left_normOver, ha, hτ]
      simp
    rw [hF, evalSplit_quartic, splitVector_points hι,
      show BitVec.cons true 0#3 = 8#4 by decide] at h4
    have h6 : PfaffianSixteen.gv (fun n => if BitVec.ofNat 4 n = 0#4 then 0 else
        if BitVec.ofNat 4 n = 8#4 then τ else ((c (BitVec.ofNat 4 n) : ℤ) : K)) =
        (τ ^ 2 + 5) ^ 2 - 16 := by
      simp only [PfaffianSixteen.gv, PfaffianSixteen.qv, Int.cast_ite, Int.cast_ofNat, Int.cast_one,
        Int.cast_zero, mul_ite, mul_zero, ite_mul, zero_mul, one_mul, mul_one,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, zero_add,
        BitVec.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte, BitVec.reduceEq, Nat.reduceAdd,
        add_zero, PfaffianSixteen.uv, PfaffianSixteen.vv, PfaffianSixteen.wv, ne_eq,
        not_false_eq_true, zero_pow, sub_zero, c]
      ring
    have h5 : (12 : K) = 0 := by linear_combination h6 - h4 + (τ ^ 2 + 7) * hτ
    norm_num at h5
  · have h4 := isUnit_of_isUnit_coeff_zero hι (by norm_num) (hGF.trans hFd) h3
    rw [hG]
    exact (associated_mul_unit_right P G h4).irreducible hP

end LevelFive

section Allocation

variable {A : Type*} [CommRing A]

/-- Two primes exchanged by a symmetry that preserves `p` and `r` up to units divide the same
factor of `p r`. -/
theorem mul_dvd_or_mul_dvd (σ : A →+* A) {x y p r : A} (hx : Prime x) (hy : Prime y)
    (hxy : σ x = y) (hyx : ¬ y ∣ x) (hp : Associated (σ p) p) (hr : Associated (σ r) r)
    (h : x ∣ p * r) : x * y ∣ p ∨ x * y ∣ r := by
  have key : ∀ q : A, Associated (σ q) q → x ∣ q → x * y ∣ q := by
    intro q hq hxq
    have h1 : y ∣ q := by
      rw [← hxy]
      exact (_root_.map_dvd σ hxq).trans hq.dvd
    obtain ⟨s, rfl⟩ := hxq
    exact mul_dvd_mul_left x ((hy.dvd_or_dvd h1).resolve_left hyx)
  rcases hx.dvd_or_dvd h with h | h
  · exact Or.inl (key p hp h)
  · exact Or.inr (key r hr h)

/-- Two divisors that already exhaust a product are its factors up to units. -/
theorem associated_and_associated [IsDomain A] {u v p r : A} (hp : p ≠ 0) (hr : r ≠ 0)
    (hu : u ∣ p) (hv : v ∣ r)
    (h : p * r ∣ u * v) : Associated u p ∧ Associated v r := by
  obtain ⟨s, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hv
  have hne : u * v ≠ 0 := mul_ne_zero (left_ne_zero_of_mul hp) (left_ne_zero_of_mul hr)
  have h1 : IsUnit (s * t) := by
    refine isUnit_of_dvd_one ((mul_dvd_mul_iff_left hne).1 ?_)
    rw [mul_one]
    exact (by ring : u * v * (s * t) = u * s * (v * t)) ▸ h
  exact ⟨associated_mul_unit_right u s (isUnit_of_mul_isUnit_left h1),
    associated_mul_unit_right v t (isUnit_of_mul_isUnit_right h1)⟩

end Allocation

section Step

variable {K : Type u} [Field K] [CharZero K] {k : ℕ}

omit [CharZero K] in
theorem aeval_zero_cofactorOver (hk : 3 ≤ k) :
    aeval (0 : NonzeroIndex k → K) (cofactorOver K k (by omega)) = 0 := by
  have h1 : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : constantCoeff (cofactorPolynomial k (by omega)) = 0 := by
    refine (isHomogeneous_cofactorPolynomial (k := k) (by omega)).coeff_eq_zero ?_
    rw [_root_.map_zero]
    omega
  rw [aeval_cofactorOver, aeval_zero, h2, _root_.map_zero]

theorem cofactorOver_ne_zero (hk : 2 ≤ k) : cofactorOver K k hk ≠ 0 := fun h =>
  cofactorPolynomial_ne_zero hk (MvPolynomial.map_injective _ Int.cast_injective
    (h.trans (_root_.map_zero _).symm))

/-- A polynomial in `b` without constant term does not divide a nonzero polynomial in `a`. -/
theorem not_splitRight_dvd_splitLeft {f g : MvPolynomial (NonzeroIndex k) K} (hf : f ≠ 0)
    (hg : aeval (0 : NonzeroIndex k → K) g = 0) : ¬ splitRight g ∣ splitLeft f := by
  rintro ⟨w, hw⟩
  refine hf (MvPolynomial.funext fun a => ?_)
  have h := congrArg (evalPair a 0) hw
  rw [_root_.map_mul, evalPair_splitLeft, evalPair_splitRight, hg, zero_mul, aeval_eq_eval] at h
  rw [_root_.map_zero]
  exact h

theorem not_splitLeft_dvd_splitRight {f g : MvPolynomial (NonzeroIndex k) K} (hf : f ≠ 0)
    (hg : aeval (0 : NonzeroIndex k → K) g = 0) : ¬ splitLeft g ∣ splitRight f := by
  rintro ⟨w, hw⟩
  refine hf (MvPolynomial.funext fun a => ?_)
  have h := congrArg (evalPair 0 a) hw
  rw [_root_.map_mul, evalPair_splitLeft, evalPair_splitRight, hg, zero_mul, aeval_eq_eval] at h
  rw [_root_.map_zero]
  exact h

/-- The bilinear form `a · b` does not divide `f(a) g(b)`. -/
theorem not_splitDot_dvd (hk : 2 ≤ k) {f g : MvPolynomial (NonzeroIndex k) K} (hf : f ≠ 0)
    (hg : g ≠ 0) : ¬ splitDot K k ∣ splitLeft f * splitRight g := by
  intro h
  rcases (prime_splitDot hk).dvd_or_dvd h with ⟨w, hw⟩ | ⟨w, hw⟩
  · refine hf (MvPolynomial.funext fun a => ?_)
    have h := congrArg (evalPair a 0) hw
    rw [_root_.map_mul, evalPair_splitLeft, evalPair_splitDot, aeval_eq_eval] at h
    rw [_root_.map_zero]
    simpa using h
  · refine hg (MvPolynomial.funext fun a => ?_)
    have h := congrArg (evalPair 0 a) hw
    rw [_root_.map_mul, evalPair_splitRight, evalPair_splitDot, aeval_eq_eval] at h
    rw [_root_.map_zero]
    simpa using h

/-- From level 6 on, some isotropic vector is no zero of the cofactor polynomial. -/
theorem exists_isotropic_regular {ι : K} (hι : ι * ι = -1) (hk : 5 ≤ k) :
    ∃ a : NonzeroIndex k → K, ∑ i, a i * a i = 0 ∧ aeval a (cofactorOver K k (by omega)) ≠ 0 := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  obtain ⟨p, q, hp, hq, hpq, -, h0, hreg⟩ := exists_stiefel_regular (R := K) hk
  have hz0 : (basis K (k + 1)).repr (mk p q) 0#(k + 1) = 0 := by
    rw [show 0#(k + 1) = BitVec.cons false 0#k by simp, repr_mk_cons_false, ← re_eq_repr_zero, hp]
  have hz := splitVector_coordinates two_ne_zero hι
    (fun m => (basis K (k + 1)).repr (mk p q) m) hz0
  simp only [repr_mk_cons_false, repr_mk_cons_true] at hz
  rw [← re_eq_repr_zero q, hq] at hz
  set a : NonzeroIndex k → K := fun i => (basis K k).repr p i.1 + ι * (basis K k).repr q i.1
    with ha
  set b : NonzeroIndex k → K := fun i => (basis K k).repr p i.1 - ι * (basis K k).repr q i.1
  have hw : splitElement ι a b 0 = mk p q := by
    rw [splitElement, hz, ofVector_repr]
  refine ⟨a, ?_, fun h => ?_⟩
  · have hs : ∀ x y : Tower K k, re k x = 0 → dot k x y =
        ∑ i : NonzeroIndex k, (basis K k).repr x i.1 * (basis K k).repr y i.1 := by
      intro x y hx
      rw [dot_eq_sum_repr, sum_eq_zero_add_sum_nonzero, ← re_eq_repr_zero, hx, zero_mul, zero_add]
    have h1 : ∑ i, a i * a i = dot k p p - dot k q q + 2 * ι * dot k p q := by
      rw [hs p p hp, hs q q hq, hs p q hp, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ha]
      linear_combination (basis K k).repr q i.1 * (basis K k).repr q i.1 * hι
    rw [h1, hpq, h0]
    ring
  · have h1 : splitValue ι (show 2 ≤ k + 1 by omega) a b 0 = 0 := by
      rw [← evalSplit_splitCofactor, evalSplit_zero_eq]
      rcases splitCofactor_coeff_zero hι (show 2 ≤ k by omega) with h2 | h2 <;>
        rw [h2] <;> simp [evalPair_splitLeft, h]
    obtain ⟨v, hv, h2⟩ := exists_eigenvector_of_splitValue_eq_zero two_ne_zero hι _ a b 0 h1
    rw [hw, mul_zero, zero_smul] at h2
    exact hv (hreg v (hreg _ h2))

/-- From level 6 on, the sum of squares does not divide the cofactor polynomial. -/
theorem not_splitNorm_dvd {ι : K} (hι : ι * ι = -1) (hk : 5 ≤ k + 1) :
    ¬ splitNorm K k ∣ splitCofactor ι (show 2 ≤ k + 1 by omega) := by
  rintro ⟨w, hw⟩
  obtain ⟨z, hz, hf⟩ := exists_isotropic_regular hι hk
  obtain ⟨a, b, t, h⟩ := exists_splitVector_eq two_ne_zero hι
    (fun m => if h : m ≠ 0#(k + 1) then z ⟨m, h⟩ else 0) (by simp)
  have hx : (fun m : NonzeroIndex (k + 1) => splitVector ι a b t m.1) = z := by
    rw [h]
    exact funext fun m => by simp [m.2]
  have h1 := congrArg (evalSplit a b t) hw
  rw [_root_.map_mul, ← toSplit_normOver two_ne_zero hι, ← toSplit_cofactorOver, evalSplit_toSplit,
    evalSplit_toSplit, hx] at h1
  refine hf (h1.trans ?_)
  have h2 : aeval z (normOver K (k + 1)) = 0 := by
    rw [← hz, normOver, _root_.map_sum]
    simp [sq]
  rw [h2, zero_mul]

/-- The split polynomial is `P G` with an irreducible factor `P` that carries `a · b`. The constant
coefficients `(a · b) p` of `P` and `r` of `G` satisfy `p r = f(a) f(b)` up to units; `p` and `r`
are symmetric under the exchange of `a` and `b` up to units, and so is `P` under `t ↦ -t`. -/
theorem exists_split_factor [IsAlgClosed K] {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k) :
    ∃ P G : Polynomial (SplitRing K k), ∃ p : SplitRing K k, Irreducible P ∧
      splitCofactor ι (show 2 ≤ k + 1 by omega) = P * G ∧ P.coeff 0 = splitDot K k * p ∧
      Associated (p * G.coeff 0)
        (splitLeft (cofactorOver K k hk) * splitRight (cofactorOver K k hk)) ∧
      Associated (swapPair K k p) p ∧ Associated (swapPair K k (G.coeff 0)) (G.coeff 0) ∧
      Associated (negEquiv K k P) P := by
  set F := splitCofactor ι (show 2 ≤ k + 1 by omega) with hF
  set M := splitLeft (cofactorOver K k hk) * splitRight (cofactorOver K k hk) with hM
  have hD := prime_splitDot (K := K) hk
  have hf := cofactorOver_ne_zero (K := K) hk
  have hDM : ¬ splitDot K k ∣ M := not_splitDot_dvd hk hf hf
  have hassoc : ∀ {A : Type u} [CommRing A] {x y : A}, x = y ∨ x = -y → Associated x y := by
    rintro A _ x y (rfl | rfl)
    · exact Associated.refl _
    · exact Associated.neg_left (Associated.refl _)
  have hF0 : Associated (F.coeff 0) (splitDot K k * M) := hassoc (splitCofactor_coeff_zero hι hk)
  have hM0 : M ≠ 0 := fun h => hDM (h ▸ dvd_zero _)
  have hF00 : F.coeff 0 ≠ 0 := fun h => mul_ne_zero hD.ne_zero hM0
    (associated_zero_iff.1 (h ▸ hF0.symm))
  have hFne : F ≠ 0 := fun h => hF00 (by rw [h, Polynomial.coeff_zero])
  have hDD : ¬ splitDot K k * splitDot K k ∣ F.coeff 0 := fun h =>
    hDM ((mul_dvd_mul_iff_left hD.ne_zero).1 (h.trans hF0.dvd))
  obtain ⟨P, hP, hPF, p, hp⟩ := exists_irreducible_factor Polynomial.constantCoeff hD hFne
    ((Dvd.intro _ rfl).trans hF0.symm.dvd)
  have hp' : P.coeff 0 = splitDot K k * p := hp
  have hneg : Associated (negEquiv K k P) P :=
    associated_of_symmetry Polynomial.constantCoeff (negEquiv K k : _ ≃+* _) hP hPF
      (hassoc (splitCofactor_neg hι _)) (Dvd.intro _ hp.symm) (by
        change _ ∣ (negEquiv K k P).coeff 0
        rw [coeff_zero_negEquiv]
        exact Dvd.intro _ hp.symm) hDD
  have hswap : Associated (swapEquiv K k P) P :=
    associated_of_symmetry Polynomial.constantCoeff (swapEquiv K k : _ ≃+* _) hP hPF
      (hassoc (splitCofactor_swap hι _)) (Dvd.intro _ hp.symm) (by
        change _ ∣ (swapEquiv K k P).coeff 0
        rw [coeff_zero_swapEquiv, hp', _root_.map_mul, swapPair_splitDot]
        exact Dvd.intro _ rfl) hDD
  obtain ⟨G, hG⟩ := hPF
  have hswapG : Associated (swapEquiv K k G) G := by
    refine Associated.of_mul_left ?_ hswap ((MulEquiv.irreducible_iff (swapEquiv K k)).2 hP).ne_zero
    rw [← _root_.map_mul, ← hG]
    exact hassoc (splitCofactor_swap hι _)
  have hcoeff : ∀ {A B : Polynomial (SplitRing K k)}, Associated A B →
      Associated (A.coeff 0) (B.coeff 0) := fun h => h.map Polynomial.constantCoeff
  refine ⟨P, G, p, hP, hG, hp', ?_, ?_, ?_, hneg⟩
  · have h : Associated (splitDot K k * (p * G.coeff 0)) (splitDot K k * M) := by
      rw [← mul_assoc, ← hp', ← Polynomial.mul_coeff_zero, ← hG]
      exact hF0
    exact Associated.of_mul_left h (Associated.refl _) hD.ne_zero
  · have h := hcoeff hswap
    rw [coeff_zero_swapEquiv, hp', _root_.map_mul, swapPair_splitDot] at h
    exact Associated.of_mul_left h (Associated.refl _) hD.ne_zero
  · have h := hcoeff hswapG
    rwa [coeff_zero_swapEquiv] at h

omit [CharZero K] in
theorem evalPair_firstPoint_splitDot (hk : 1 ≤ k) (β : K) :
    evalPair (firstPoint K k β) (firstPoint K k β) (splitDot K k) = β * β := by
  rw [evalPair_splitDot, sum_firstPoint hk]

/-- The first factor carries more than `a · b`. -/
theorem not_isUnit_of_coeff_zero [IsAlgClosed K] {ι : K} (hι : ι * ι = -1) (hk : 4 ≤ k)
    {P : Polynomial (SplitRing K k)} {p : SplitRing K k}
    (hP : P ∣ splitCofactor ι (show 2 ≤ k + 1 by omega)) (hn : Associated (negEquiv K k P) P)
    (hp : P.coeff 0 = splitDot K k * p) : ¬ IsUnit p := by
  intro h
  obtain ⟨c, hc, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 h
  obtain ⟨l, -, h1⟩ := eq_of_dvd_splitCofactor hι (by omega) hP hn hc.ne_zero hp
    (evalPair_firstPoint_splitDot (by omega))
  exact not_splitNorm_dvd hι (by omega) ((Dvd.intro_left _ h1.symm).trans hP)

/-- The induction step: from level 6 on, irreducibility passes from one level to the next. -/
theorem irreducible_cofactorOver_succ [IsAlgClosed K] (hk : 5 ≤ k)
    (h : Irreducible (cofactorOver K k (by omega))) :
    Irreducible (cofactorOver K (k + 1) (by omega)) := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by norm_num)
  rw [sq] at hι
  refine irreducible_of_toSplit two_ne_zero hι ?_
  rw [toSplit_cofactorOver]
  obtain ⟨P, G, p, hP, hPG, hp, hpG, hsp, hsG, hn⟩ :=
    exists_split_factor hι (show 2 ≤ k by omega)
  have hf := cofactorOver_ne_zero (K := K) (show 2 ≤ k by omega)
  have hx := prime_splitLeft h.prime
  have hy := prime_splitRight h.prime
  have hne := mul_ne_zero hx.ne_zero hy.ne_zero
  have hne' : p * G.coeff 0 ≠ 0 := fun h => hne (associated_zero_iff.1 (h ▸ hpG.symm))
  have hPF : P ∣ splitCofactor ι (show 2 ≤ k + 1 by omega) := Dvd.intro _ hPG.symm
  rcases mul_dvd_or_mul_dvd (swapPair K k : _ →+* _) hx hy (swapPair_splitLeft _)
    (not_splitRight_dvd_splitLeft hf (aeval_zero_cofactorOver (by omega))) hsp hsG
    ((Dvd.intro _ rfl).trans hpG.symm.dvd) with h1 | h1
  · have h2 := (associated_and_associated (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne') h1
      (one_dvd _) (by rw [mul_one]; exact hpG.dvd)).2
    have h3 := isUnit_of_isUnit_coeff_zero hι _ (Dvd.intro_left _ hPG.symm)
      (h2.isUnit isUnit_one)
    rw [hPG]
    exact (associated_mul_unit_right P G h3).irreducible hP
  · have h2 := (associated_and_associated (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')
      (one_dvd _) h1 (by rw [one_mul]; exact hpG.dvd)).1
    exact absurd (h2.isUnit isUnit_one) (not_isUnit_of_coeff_zero hι (by omega) hPF hn hp)

end Step

section Base

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {k : ℕ}

open SpectrumPoint

omit [IsAlgClosed K] in
theorem spectrumPoint_primeToThree {ι : K} (hι : ι * ι = -1) {x : K}
    (hx : splitValue ι (show 2 ≤ 4 + 1 by norm_num) (leftPoint ι coordinate)
      (rightPoint ι coordinate) x = 0) : PrimeToThree (x * x) := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  obtain ⟨v, hv, h⟩ := exists_eigenvector_of_splitValue_eq_zero two_ne_zero hι _ _ _ x hx
  have hw : splitElement ι (leftPoint ι coordinate) (rightPoint ι coordinate) 0 =
      ofVector fun m => (coordinate m : K) := by
    rw [splitElement, splitVector_points hι]
    congr 1
    funext m
    by_cases h0 : m = 0#5
    · subst h0
      simp [coordinate]
    by_cases h1 : m = BitVec.cons true 0#4
    · subst h1
      rw [ite_eq_right h0, ite_eq_left rfl, show coordinate (BitVec.cons true 0#4) = 0 by decide,
        Int.cast_zero]
    · rw [ite_eq_right h0, ite_eq_right h1]
  rw [hw] at h
  rcases eigenvalue_spectrumPoint hv h with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨-10, by rw [h]; norm_num, by norm_num⟩
  · exact Or.inr ⟨-20, by rw [h]; norm_num, by norm_num⟩

/-- The cofactor polynomial of level 6 is irreducible. -/
theorem irreducible_cofactorOver_five : Irreducible (cofactorOver K 5 (by norm_num)) := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by norm_num)
  rw [sq] at hι
  refine irreducible_of_toSplit two_ne_zero hι ?_
  rw [toSplit_cofactorOver (k := 4)]
  obtain ⟨P, G, p, hP, hPG, hp, hpG, hsp, hsG, hn⟩ :=
    exists_split_factor hι (show 2 ≤ 4 by norm_num)
  have hq := (irreducible_normOver (K := K) two_ne_zero hι (k := 3) (by norm_num)).prime
  have hg := (irreducible_quarticOver (K := K)).prime
  have hq0 : aeval (0 : NonzeroIndex 4 → K) (normOver K 4) = 0 := by simp [normOver]
  have hg0 : aeval (0 : NonzeroIndex 4 → K) (quarticOver K) = 0 :=
    (aeval_quarticOver (fun _ => 0) rfl).trans (by simp [PfaffianSixteen.gv, PfaffianSixteen.qv,
      PfaffianSixteen.uv, PfaffianSixteen.vv, PfaffianSixteen.wv])
  have hpG' : Associated (p * G.coeff 0)
      (splitLeft (normOver K 4) * splitRight (normOver K 4) *
        (splitLeft (quarticOver K) * splitRight (quarticOver K))) := by
    rw [cofactorOver_four] at hpG
    refine hpG.trans (Associated.of_eq ?_)
    simp only [splitLeft, splitRight, _root_.map_mul]
    ring
  have hqa := prime_splitLeft hq
  have hqb := prime_splitRight hq
  have hga := prime_splitLeft hg
  have hgb := prime_splitRight hg
  have hqq := mul_ne_zero hqa.ne_zero hqb.ne_zero
  have hgg := mul_ne_zero hga.ne_zero hgb.ne_zero
  have hne : p * G.coeff 0 ≠ 0 := fun h =>
    mul_ne_zero hqq hgg (associated_zero_iff.1 (h ▸ hpG'.symm))
  have hp0 := left_ne_zero_of_mul hne
  have hr0 := right_ne_zero_of_mul hne
  have hPF : P ∣ splitCofactor ι (show 2 ≤ 4 + 1 by norm_num) := Dvd.intro _ hPG.symm
  have hGF : G ∣ splitCofactor ι (show 2 ≤ 4 + 1 by norm_num) := Dvd.intro_left _ hPG.symm
  have hrel : IsRelPrime (splitLeft (normOver K 4) * splitRight (normOver K 4))
      (splitLeft (quarticOver K) * splitRight (quarticOver K)) := by
    have h1 : ¬ splitLeft (quarticOver K) ∣ splitLeft (normOver K 4) := by
      rintro ⟨w, hw⟩
      let z : BitVec 4 → K := fun m => if m = 1#4 ∨ m = 10#4 then 1 else 0
      have h2 := congrArg (evalPair (fun m : NonzeroIndex 4 => z m.1) 0) hw
      rw [_root_.map_mul, evalPair_splitLeft, evalPair_splitLeft,
        aeval_quarticOver z (by simp [z])] at h2
      have h3 : PfaffianSixteen.gv (fun n => z (BitVec.ofNat 4 n)) = 0 := by
        simp only [PfaffianSixteen.gv, PfaffianSixteen.qv, mul_ite, mul_one, mul_zero,
          Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, zero_add, BitVec.reduceEq,
          or_false, ↓reduceIte, Nat.reduceAdd, or_self, add_zero, or_true, PfaffianSixteen.uv,
          PfaffianSixteen.vv, PfaffianSixteen.wv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sub_zero, z]
        norm_num
      have h4 : aeval (fun m : NonzeroIndex 4 => z m.1) (normOver K 4) = 2 := by
        have h5 : ∑ m : NonzeroIndex 4, z m.1 * z m.1 =
            ∑ m : NonzeroIndex 4, ((if m.1 = 1#4 then 1 else 0) + if m.1 = 10#4 then 1 else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h6 : m.1 = 1#4
          · simp [z, h6]
          · simp [z, h6]
        rw [Finset.sum_add_distrib, sum_ite_index (by decide), sum_ite_index (by decide)] at h5
        rw [normOver, _root_.map_sum]
        simp only [_root_.map_pow, aeval_X]
        simp only [sq]
        rw [h5]
        norm_num
      rw [h3, h4, zero_mul] at h2
      norm_num at h2
    have h2 : ¬ splitRight (quarticOver K) ∣ splitRight (normOver K 4) := fun h => h1 (by
      have h3 := _root_.map_dvd (swapPair K 4) h
      rwa [swapPair_splitRight, swapPair_splitRight] at h3)
    refine IsRelPrime.mul_right ?_ ?_
    · refine (hga.irreducible.isRelPrime_iff_not_dvd.2 fun h => ?_).symm
      exact (hga.dvd_or_dvd h).elim h1 (not_splitLeft_dvd_splitRight hq.ne_zero hg0)
    · refine (hgb.irreducible.isRelPrime_iff_not_dvd.2 fun h => ?_).symm
      exact (hgb.dvd_or_dvd h).elim (not_splitRight_dvd_splitLeft hq.ne_zero hg0) h2
  have hN : ∀ {β : K}, evalPair (firstPoint K 4 β) (firstPoint K 4 β)
      (splitLeft (normOver K 4) * splitRight (normOver K 4)) = β * β * (β * β) := by
    intro β
    rw [_root_.map_mul, evalPair_left_normOver, evalPair_right_normOver,
      sum_firstPoint (by norm_num)]
  have hsub : ∑ i : NonzeroIndex 4, (coordinate (BitVec.cons false i.1) *
      coordinate (BitVec.cons false i.1) - coordinate (BitVec.cons true i.1) *
        coordinate (BitVec.cons true i.1)) = 6 := by decide
  have hcross : ∑ i : NonzeroIndex 4, coordinate (BitVec.cons false i.1) *
      coordinate (BitVec.cons true i.1) = 0 := by decide
  have hadd : ∑ i : NonzeroIndex 4, (coordinate (BitVec.cons false i.1) *
      coordinate (BitVec.cons false i.1) + coordinate (BitVec.cons true i.1) *
        coordinate (BitVec.cons true i.1)) = 10 := by decide
  have hN' : evalPair (leftPoint ι coordinate) (rightPoint ι coordinate)
      (splitLeft (normOver K 4) * splitRight (normOver K 4)) = 36 := by
    rw [_root_.map_mul, evalPair_left_normOver, evalPair_right_normOver, sum_leftPoint_sq hι,
      sum_rightPoint_sq hι, hsub, hcross]
    norm_num
  have hD' : evalPair (leftPoint ι coordinate) (rightPoint ι coordinate) (splitDot K 4) = 10 := by
    rw [evalPair_splitDot, sum_leftPoint_mul_rightPoint hι, hadd]
    norm_num
  have hunit : ∀ {u v : SplitRing K 4}, Associated u v → ∃ c : K, v = u * C c := by
    rintro u v ⟨w, rfl⟩
    obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 w.isUnit
    exact ⟨c, by rw [hc]⟩
  have hdvd := hpG'.symm.dvd
  rcases mul_dvd_or_mul_dvd (swapPair K 4 : _ →+* _) hqa hqb (swapPair_splitLeft _)
      (not_splitRight_dvd_splitLeft hq.ne_zero hq0) hsp hsG
      ((Dvd.intro (splitRight (normOver K 4) *
        (splitLeft (quarticOver K) * splitRight (quarticOver K))) (by ring)).trans hdvd :
          splitLeft (normOver K 4) ∣ _) with h1 | h1 <;>
    rcases mul_dvd_or_mul_dvd (swapPair K 4 : _ →+* _) hga hgb (swapPair_splitLeft _)
      (not_splitRight_dvd_splitLeft hg.ne_zero hg0) hsp hsG
      ((Dvd.intro_left (splitLeft (normOver K 4) * splitRight (normOver K 4) *
        splitRight (quarticOver K)) (by ring)).trans hdvd : splitLeft (quarticOver K) ∣ _)
      with h2 | h2
  · have h3 := (associated_and_associated hp0 hr0 (hrel.mul_dvd h1 h2) (one_dvd _)
      (by rw [mul_one]; exact hpG'.dvd)).2
    have h4 := isUnit_of_isUnit_coeff_zero hι _ hGF (h3.isUnit isUnit_one)
    rw [hPG]
    exact (associated_mul_unit_right P G h4).irreducible hP
  · obtain ⟨c, hc⟩ := hunit (associated_and_associated hp0 hr0 h1 h2 hpG'.dvd).1
    refine (false_of_dvd_splitCofactor hι (by norm_num) hPF (g := splitDot K 4 *
      (splitLeft (normOver K 4) * splitRight (normOver K 4))) (c := c) (n := 120)
      (by rw [hp, hc, ← mul_assoc]) ?_ (by norm_num) ?_
      fun x => spectrumPoint_primeToThree hι).elim
    · rw [_root_.map_mul, hN, evalPair_firstPoint_splitDot (by norm_num)]
      ring
    · rw [_root_.map_mul, hN', hD']
      norm_num
  · obtain ⟨c, hc⟩ := hunit (associated_and_associated hp0 hr0 h2 h1
      (by rw [mul_comm (splitLeft (quarticOver K) * _)]; exact hpG'.dvd)).2
    refine (false_of_dvd_splitCofactor hι (by norm_num) hGF (c := c) (n := 12) hc ?_
      (by norm_num) ?_
      fun x => spectrumPoint_primeToThree hι).elim
    · rw [hN]
      ring
    · rw [hN']
      norm_num
  · have h3 := (associated_and_associated hp0 hr0 (one_dvd _) (hrel.mul_dvd h1 h2)
      (by rw [one_mul]; exact hpG'.dvd)).1
    exact absurd (h3.isUnit isUnit_one) (not_isUnit_of_coeff_zero hι (by norm_num) hPF hn hp)

/-- The cofactor polynomial of level `n = k + 1 ≥ 6` is irreducible over an algebraically closed
field of characteristic zero. -/
theorem irreducible_cofactorOver_of_isAlgClosed (hk : 5 ≤ k) :
    Irreducible (cofactorOver K k (by omega)) := by
  induction k, hk using Nat.le_induction with
  | base => exact irreducible_cofactorOver_five
  | succ k hk ih => exact irreducible_cofactorOver_succ hk ih

end Base

section Descent

variable {k : ℕ}

/-- A polynomial with a constant image under an injective coefficient map is constant. -/
theorem eq_C_of_map_eq_C {R S σ : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) {f : MvPolynomial σ R} {s : S}
    (h : MvPolynomial.map φ f = C s) : f = C (f.coeff 0) := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  by_cases hm : m = 0
  · subst hm
    simp
  · have h2 := congrArg (fun q : MvPolynomial σ S => q.coeff m) h
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_C, hm, ite_false] at h2
    simp only [MvPolynomial.coeff_C, hm, ite_false]
    exact (map_eq_zero_iff φ hφ).1 h2

theorem isUnit_of_isUnit_map {R S σ : Type*} [Field R] [Field S] (φ : R →+* S)
    {f : MvPolynomial σ R} (h : IsUnit (MvPolynomial.map φ f)) : IsUnit f := by
  obtain ⟨s, hs, hf⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 h
  have h1 := eq_C_of_map_eq_C φ.injective hf
  have h3 : f.coeff 0 ≠ 0 := fun h4 => by
    rw [h1, h4, _root_.map_zero, _root_.map_zero] at h
    exact not_isUnit_zero h
  rw [h1]
  exact (isUnit_iff_ne_zero.2 h3).map C

/-- Irreducibility descends along an extension of fields. -/
theorem irreducible_of_irreducible_map {R S σ : Type*} [Field R] [Field S] (φ : R →+* S)
    {f : MvPolynomial σ R} (h : Irreducible (MvPolynomial.map φ f)) : Irreducible f := by
  refine ⟨fun h2 => h.not_isUnit (h2.map _), fun x y hxy => ?_⟩
  rw [hxy, _root_.map_mul] at h
  exact (h.isUnit_or_isUnit rfl).imp (isUnit_of_isUnit_map φ) (isUnit_of_isUnit_map φ)

/-- The cofactor polynomial of every level `n = k + 1 ≥ 6` is irreducible over every field of
characteristic zero. Over `ℂ` this is absolute irreducibility. -/
theorem irreducible_cofactorOver {K : Type u} [Field K] [CharZero K] (hk : 5 ≤ k) :
    Irreducible (cofactorOver K k (by omega)) := by
  let φ := algebraMap K (AlgebraicClosure K)
  have _ : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap φ.injective
  have h : MvPolynomial.map φ (cofactorOver K k (by omega)) =
      cofactorOver (AlgebraicClosure K) k (by omega) := by
    rw [cofactorOver, MvPolynomial.map_map]
    rfl
  refine irreducible_of_irreducible_map φ ?_
  rw [h]
  exact irreducible_cofactorOver_of_isAlgClosed hk

/-- The sum of squares in at least 7 variables is irreducible over every field of characteristic
zero. -/
theorem irreducible_normOver_of_charZero {K : Type u} [Field K] [CharZero K] (hk : 3 ≤ k) :
    Irreducible (normOver K k) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let φ := algebraMap K (AlgebraicClosure K)
  have _ : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap φ.injective
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) (n := 2) (by norm_num)
  rw [sq] at hι
  refine irreducible_of_irreducible_map φ ?_
  have h : MvPolynomial.map φ (normOver K (k + 1)) = normOver (AlgebraicClosure K) (k + 1) := by
    simp [normOver]
  rw [h]
  exact irreducible_normOver two_ne_zero hι (by omega)

/-- The integer cofactor polynomial takes a unit value at a basis vector. -/
theorem isUnit_eval_cofactorPolynomial (hk : 2 ≤ k) {c : BitVec k} (hc : c ≠ 0#k) :
    IsUnit (eval (fun m : NonzeroIndex k => if m.1 = c then (1 : ℤ) else 0)
      (cofactorPolynomial k hk)) := by
  let _ : StarRing ℚ := starRingOfComm
  have _ : TrivialStar ℚ := ⟨fun _ => rfl⟩
  set N := eval (fun m : NonzeroIndex k => if m.1 = c then (1 : ℤ) else 0)
    (cofactorPolynomial k hk) with hN
  let z : BitVec k → ℚ := fun m => if m = c then 1 else 0
  have he : ofVector z = e ℚ k c := (basis ℚ k).ext_elem fun m => by
    rw [repr_ofVector, repr_e]
    simp only [z, eq_comm]
  have h1 := det_mulLeft_ofVector hk z (by simp [z, hc.symm])
  have h2 : evalAt z (cofactorPolynomial k hk) = (N : ℚ) := by
    rw [hN, evalAt, ← eq_intCast (Int.castRingHom ℚ), ← eval₂_id, eval₂_comp_left]
    congr 1
    funext m
    simp only [z, Function.comp]
    split_ifs <;> simp
  have h3 : ∑ m, z m * z m = 1 := by simp [z]
  rw [h2, h3, one_mul, he] at h1
  have h4 : mulLeft ℚ k (e ℚ k c) ∘ₗ mulLeft ℚ k (e ℚ k c) = (-1 : ℚ) • LinearMap.id :=
    LinearMap.ext fun v => (e_mul_e_mul_self hc v).trans (neg_one_smul ℚ v).symm
  have h5 := congrArg LinearMap.det h4
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one, h1] at h5
  have h6 : ((N : ℚ) ^ 4) ^ 2 = 1 := by
    rw [show (N : ℚ) ^ 4 = (N : ℚ) ^ 2 * (N : ℚ) ^ 2 by ring, h5, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have h7 : N ^ 8 = 1 := by
    have h8 : (N : ℚ) ^ 8 = 1 := by rw [← h6]; ring
    exact_mod_cast h8
  exact IsUnit.of_pow_eq_one h7 (by norm_num)

/-- The integer cofactor polynomial of every level `n = k + 1 ≥ 6` is irreducible. -/
theorem irreducible_cofactorPolynomial (hk : 5 ≤ k) :
    Irreducible (cofactorPolynomial k (by omega)) := by
  have h : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (cofactorPolynomial k (by omega))) :=
    irreducible_cofactorOver (K := ℚ) hk
  have hval := isUnit_eval_cofactorPolynomial (show 2 ≤ k by omega)
    (one_index_ne_zero (show 1 ≤ k by omega))
  have key : ∀ x y : MvPolynomial (NonzeroIndex k) ℤ, cofactorPolynomial k (by omega) = x * y →
      IsUnit (MvPolynomial.map (Int.castRingHom ℚ) x) → IsUnit x := by
    intro x y hxy hx
    obtain ⟨s, -, hs⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hx
    have h1 := eq_C_of_map_eq_C (RingHom.injective_int (Int.castRingHom ℚ)) hs
    rw [hxy, _root_.map_mul, h1, eval_C] at hval
    rw [h1]
    exact (isUnit_of_mul_isUnit_left hval).map C
  refine ⟨fun h1 => h.not_isUnit (h1.map _), fun x y hxy => ?_⟩
  rw [hxy, _root_.map_mul] at h
  exact (h.isUnit_or_isUnit rfl).imp (key x y hxy) (key y x (hxy.trans (mul_comm x y)))

end Descent

end Tower

end CayleyDickson
