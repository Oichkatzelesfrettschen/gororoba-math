/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.ParameterTowerLaws
public import GororobaMath.CayleyDickson.PadicSplitting
public import GororobaMath.HasseMinkowski.Main

/-!
# Rational splitting of parameterized Cayley-Dickson algebras via Hasse-Minkowski and Meyer

Convention: `ParamTower γ k` (`GororobaMath.CayleyDickson.ParameterTower`) is the `k`-fold
Cayley-Dickson double of a commutative ring `R` with trivial star and doubling parameters
`γ : ℕ → R`. Its norm `ParamTower.normSq x` is the diagonal quadratic form
`∑ p : BitVec k, weight γ k p * x_p ^ 2`, where `weight γ k p` multiplies `-γ i` over the set
bits `i < k` of `p`.

This module extends `GororobaMath.CayleyDickson.PadicSplitting` (which settled the standard
`γ = -1` tower over `ℚ_[p]`) to arbitrary rational parameter sequences `γ : ℕ → ℚ` through
`GororobaMath.HasseMinkowski` (`HasseMinkowski.hasseMinkowski` and `HasseMinkowski.meyer`):

* Over any field `K`, a quaternion norm form `⟨1, -a, -b, a b⟩` (`a ≠ 0`, `b ≠ 0`) is isotropic
  if and only if `HasseMinkowski.hilbertSym a b = 1`, via the Brahmagupta-Fibonacci identity
  `(x₀² - a x₁²)(x₂² - a x₃²) = (x₀ x₂ + a x₁ x₃)² - a (x₀ x₃ + x₁ x₂)²`.
* At level `k = 2` over `ℚ` (`γ 0 ≠ 0`, `γ 1 ≠ 0`), `ParamTower γ 2` has a nonzero norm-zero
  element (equivalently, nonzero zero divisors) if and only if the real Hilbert symbol
  `(γ 0, γ 1)_ℝ = 1` (equivalently `0 < γ 0 ∨ 0 < γ 1`) and every local `p`-adic Hilbert symbol
  `(γ 0, γ 1)_(ℚ_[p]) = 1`; by Hilbert reciprocity (`HasseMinkowski.hilbertReciprocity`), the
  finite `p`-adic conditions alone already force `(γ 0, γ 1)_ℝ = 1`.
* At every level `k ≥ 3` over `ℚ` (`finrank ℚ (ParamTower γ k) = 2 ^ k ≥ 8 ≥ 5`), `ParamTower γ k`
  has a nonzero norm-zero element if and only if `∃ i < k, 0 ≤ γ i` (equivalently, when
  `∀ i < k, γ i ≠ 0`, `∃ i < k, 0 < γ i`, by `HasseMinkowski.meyer`). At `k = 3`, alternativity
  makes norm-zero isotropy equivalent to the existence of nonzero zero divisors.

## Main results

* `ParamTower.normQuadForm`, `ParamTower.normQuadForm_apply`: `ParamTower.normSq` as a
  `QuadraticForm R (ParamTower γ k)`.
* `ParamTower.isotropic_quatWeights_iff_hilbertSym`: field-general Brahmagupta-Fibonacci rank-4
  criterion `Isotropic ⟨1, -a, -b, a b⟩ ↔ hilbertSym a b = 1`.
* `ParamTower.exists_normSq_eq_zero_two_iff_local`,
  `ParamTower.exists_normSq_eq_zero_two_iff_real_and_padic`,
  `ParamTower.exists_normSq_eq_zero_two_iff_padic`,
  `ParamTower.exists_mul_eq_zero_two_iff_local`: local-global rational splitting at `k = 2`.
* `ParamTower.exists_normSq_eq_zero_of_three_le_iff`,
  `ParamTower.exists_normSq_eq_zero_of_three_le_iff_pos`,
  `ParamTower.exists_mul_eq_zero_three_iff`: Meyer indefiniteness criterion at `k ≥ 3` and zero
  divisors at `k = 3`.
-/

@[expose] public section

open Module QuadraticMap HasseMinkowski

namespace CayleyDickson

namespace ParamTower

universe u

section NormQuadForm

variable {R : Type u} [CommRing R] [StarRing R]

/-- The norm `ParamTower.normSq` packaged as a `QuadraticForm R (ParamTower γ k)`. -/
noncomputable def normQuadForm (γ : ℕ → R) (k : ℕ) : QuadraticForm R (ParamTower γ k) :=
  (weightedSumSquares R (weight γ k)).comp (basis γ k).equivFun.toLinearMap

theorem normQuadForm_apply (γ : ℕ → R) (k : ℕ) (x : ParamTower γ k) :
    normQuadForm γ k x = normSq x := by
  rw [normQuadForm, QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
    weightedSumSquares_apply, normSq_eq_sum_repr]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Module.Basis.equivFun_apply, smul_eq_mul, _root_.sq]

/-- Coordinate isometry identifying `normQuadForm γ k` with `weightedSumSquares R (weight γ k)`. -/
noncomputable def normQuadFormIsometryEquiv (γ : ℕ → R) (k : ℕ) :
    (normQuadForm γ k).IsometryEquiv (weightedSumSquares R (weight γ k)) where
  toLinearEquiv := (basis γ k).equivFun
  map_app' _ := rfl

theorem normQuadForm_equivalent_weightedSumSquares (γ : ℕ → R) (k : ℕ) :
    (normQuadForm γ k).Equivalent (weightedSumSquares R (weight γ k)) :=
  ⟨normQuadFormIsometryEquiv γ k⟩

theorem isotropic_normQuadForm_iff (γ : ℕ → R) (k : ℕ) :
    HasseMinkowski.Isotropic (normQuadForm γ k) ↔ ∃ x : ParamTower γ k, x ≠ 0 ∧ normSq x = 0 := by
  simp only [HasseMinkowski.Isotropic, normQuadForm_apply]

end NormQuadForm

section ZeroDivisors

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K]

/-- Over a field, every nonzero element of `ParamTower γ k` with `normSq x = 0` is a zero
divisor via `x * star x = normSq x • 1`. -/
theorem exists_mul_eq_zero_of_normSq_eq_zero {γ : ℕ → K} {k : ℕ} {x : ParamTower γ k}
    (hx : x ≠ 0) (h0 : normSq x = 0) : ∃ y : ParamTower γ k, y ≠ 0 ∧ x * y = 0 :=
  ⟨star x, star_ne_zero.2 hx, by rw [(mul_star_eq_normSq x).1, h0, zero_smul]⟩

/-- At level `k = 2` over a field, nonzero `x`, `y` with `x * y = 0` exist iff a nonzero element of
norm `0` exists. -/
theorem exists_mul_eq_zero_two_iff_normSq_eq_zero {γ : ℕ → K} :
    (∃ x y : ParamTower γ 2, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ↔
      ∃ x : ParamTower γ 2, x ≠ 0 ∧ normSq x = 0 := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨x, hx, by_contra fun hn => hy ?_⟩
    have h1 : star x * (x * y) = normSq x • y := by
      rw [← mul_assoc_two, (mul_star_eq_normSq x).2, smul_mul_assoc, one_mul]
    rw [hxy, mul_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left hn
  · rintro ⟨x, hx, h0⟩
    obtain ⟨y, hy, hxy⟩ := exists_mul_eq_zero_of_normSq_eq_zero hx h0
    exact ⟨x, y, hx, hy, hxy⟩

/-- At level `k = 3` over a field, nonzero `x`, `y` with `x * y = 0` exist iff a nonzero element of
norm `0` exists. -/
theorem exists_mul_eq_zero_three_iff_normSq_eq_zero {γ : ℕ → K} :
    (∃ x y : ParamTower γ 3, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ↔
      ∃ x : ParamTower γ 3, x ≠ 0 ∧ normSq x = 0 := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨x, hx, by_contra fun hn => hy ?_⟩
    have h1 : star x * (x * y) = normSq x • y := star_mul_mul_of_assoc mul_assoc_two x y
    rw [hxy, mul_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left hn
  · rintro ⟨x, hx, h0⟩
    obtain ⟨y, hy, hxy⟩ := exists_mul_eq_zero_of_normSq_eq_zero hx h0
    exact ⟨x, y, hx, hy, hxy⟩

end ZeroDivisors

section BrahmaguptaRankFour

variable {K : Type u} [Field K]

/-- Over any field `K`, for nonzero `a` and `b`, the quaternion norm form `⟨1, -a, -b, a b⟩` is
isotropic if and only if the Hilbert symbol `(a, b)_K = 1`. -/
theorem isotropic_quatWeights_iff_hilbertSym {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    HasseMinkowski.Isotropic (weightedSumSquares K ![1, -a, -b, a * b]) ↔ hilbertSym a b = 1 := by
  have eval4 : ∀ v : Fin 4 → K,
      weightedSumSquares K ![1, -a, -b, a * b] v =
        v 0 ^ 2 - a * v 1 ^ 2 - b * v 2 ^ 2 + a * b * v 3 ^ 2 := by
    intro v
    simp only [weightedSumSquares_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul]
    ring
  rw [hilbertSym_eq_one_iff ha hb]
  constructor
  · rintro ⟨v, hv, h0⟩
    rw [eval4] at h0
    by_cases hc : v 2 ^ 2 - a * v 3 ^ 2 = 0
    · by_cases h23 : v 2 = 0 ∧ v 3 = 0
      · have h01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra h
          push Not at h
          apply hv
          funext i
          fin_cases i
          · exact h.1
          · exact h.2
          · exact h23.1
          · exact h23.2
        refine ⟨v 0, v 1, 0, ?_, ?_⟩
        · intro heq
          rcases h01 with h0' | h1'
          · exact h0' (congrArg Prod.fst heq)
          · exact h1' (congrArg (fun t : K × K × K => t.2.1) heq)
        · rw [h23.1, h23.2] at h0
          linear_combination h0
      · refine ⟨v 2, v 3, 0, ?_, ?_⟩
        · intro heq
          exact h23 ⟨congrArg Prod.fst heq, congrArg (fun t : K × K × K => t.2.1) heq⟩
        · linear_combination hc
    · set c : K := v 2 ^ 2 - a * v 3 ^ 2
      refine ⟨v 0 * v 2 + a * v 1 * v 3, v 0 * v 3 + v 1 * v 2, c, ?_, ?_⟩
      · intro heq
        exact hc (congrArg (fun t : K × K × K => t.2.2) heq)
      · have hid : (v 0 * v 2 + a * v 1 * v 3) ^ 2 - a * (v 0 * v 3 + v 1 * v 2) ^ 2 =
            (v 0 ^ 2 - a * v 1 ^ 2) * (v 2 ^ 2 - a * v 3 ^ 2) := by ring
        rw [hid]
        have hrel : v 0 ^ 2 - a * v 1 ^ 2 = b * c := by linear_combination h0
        rw [hrel]
        ring
  · rintro ⟨z, x, y, hne, h0⟩
    refine ⟨![z, x, y, 0], ?_, ?_⟩
    · intro hv
      apply hne
      have h0' : z = 0 := congrFun hv 0
      have h1' : x = 0 := congrFun hv 1
      have h2' : y = 0 := congrFun hv 2
      exact Prod.ext h0' (Prod.ext h1' h2')
    · rw [eval4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination h0

end BrahmaguptaRankFour

section RationalSplitting

/-- Explicit equivalence `BitVec 2 ≃ Fin 4` matching `0#2, 1#2, 2#2, 3#2` to `0, 1, 2, 3`. -/
private def bitVecTwoEquivFinFour : BitVec 2 ≃ Fin 4 where
  toFun p := ⟨p.toNat, p.isLt⟩
  invFun i := BitVec.ofNat 2 i.val
  left_inv p := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.isLt]
  right_inv i := by
    apply Fin.ext
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt]

private theorem weight_two_eq_quatWeights {K : Type*} [Field K] (γ : ℕ → K) (i : Fin 4) :
    weight γ 2 (bitVecTwoEquivFinFour.symm i) = ![1, -γ 0, -γ 1, γ 0 * γ 1] i := by
  fin_cases i
  · change weight γ 2 0#2 = 1
    rw [weight_zero]
  · change weight γ 2 1#2 = -γ 0
    rw [weight_of_not_msb (by decide), show (1#2 : BitVec 2).setWidth 1 = 1#1 by decide,
      weight_of_msb (by decide), show (1#1 : BitVec 1).setWidth 0 = 0#0 by decide,
      weight_zero, mul_one]
  · change weight γ 2 2#2 = -γ 1
    rw [weight_of_msb (by decide), show (2#2 : BitVec 2).setWidth 1 = 0#1 by decide,
      weight_zero, mul_one]
  · change weight γ 2 3#2 = γ 0 * γ 1
    rw [weight_of_msb (by decide), show (3#2 : BitVec 2).setWidth 1 = 1#1 by decide,
      weight_of_msb (by decide), show (1#1 : BitVec 1).setWidth 0 = 0#0 by decide,
      weight_zero, mul_one]
    ring

/-- Reindexing isometry between `weightedSumSquares K (weight γ 2)` and
`weightedSumSquares K ![1, -γ 0, -γ 1, γ 0 * γ 1]`. -/
private noncomputable def weightedSumSquaresTwoEquiv {K : Type*} [Field K] (γ : ℕ → K) :
    (weightedSumSquares K (weight γ 2)).IsometryEquiv
      (weightedSumSquares K ![1, -γ 0, -γ 1, γ 0 * γ 1]) where
  toLinearEquiv := LinearEquiv.funCongrLeft K K bitVecTwoEquivFinFour.symm
  map_app' f := by
    simp only [weightedSumSquares_apply, smul_eq_mul]
    rw [← bitVecTwoEquivFinFour.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weight_two_eq_quatWeights]
    rfl

private theorem weight_map_cast {K : Type*} [Field K] [CharZero K] (γ : ℕ → ℚ) :
    ∀ (k : ℕ) (p : BitVec k),
      ((weight (R := ℚ) γ k p : ℚ) : K) = weight (fun i => (γ i : K)) k p
  | 0, _ => by
    simp only [weight]
    exact Rat.cast_one
  | k + 1, p => by
    cases h : p.msb
    · rw [weight_of_not_msb h, weight_of_not_msb h, weight_map_cast γ k]
    · rw [weight_of_msb h, weight_of_msb h, Rat.cast_mul, Rat.cast_neg, weight_map_cast γ k]

private theorem baseChange_normQuadForm_two_equivalent {K : Type*} [Field K] [Algebra ℚ K]
    [CharZero K] (γ : ℕ → ℚ) :
    (QuadraticForm.baseChange K (normQuadForm γ 2)).Equivalent
      (weightedSumSquares K ![1, -(γ 0 : K), -(γ 1 : K), (γ 0 : K) * (γ 1 : K)]) := by
  have h1 := (normQuadForm_equivalent_weightedSumSquares γ 2).baseChange (A := K)
  have h2 := baseChange_weightedSumSquares (R := ℚ) (A := K) (weight γ 2)
  have hfn : (fun p => algebraMap ℚ K (weight γ 2 p)) = weight (fun i => (γ i : K)) 2 := by
    funext p
    rw [eq_ratCast, weight_map_cast (K := K)]
  rw [hfn] at h2
  exact (h1.trans h2).trans ⟨weightedSumSquaresTwoEquiv (fun i => (γ i : K))⟩

/-- **Level `k = 2` Hasse-Minkowski splitting over `ℚ`**: for nonzero rational parameters
`γ 0`, `γ 1`, the rational quaternion algebra `ParamTower γ 2` has a nonzero norm-zero element
if and only if `(γ 0, γ 1)_ℝ = 1` and `(γ 0, γ 1)_(ℚ_[p]) = 1` for every prime `p`. -/
theorem exists_normSq_eq_zero_two_iff_local {γ : ℕ → ℚ} (h0 : γ 0 ≠ 0) (h1 : γ 1 ≠ 0) :
    (∃ x : ParamTower γ 2, x ≠ 0 ∧ normSq x = 0) ↔
      hilbertSym (γ 0 : ℝ) (γ 1 : ℝ) = 1 ∧
        ∀ (p : ℕ) [Fact p.Prime], hilbertSym (γ 0 : ℚ_[p]) (γ 1 : ℚ_[p]) = 1 := by
  have : FiniteDimensional ℚ (ParamTower γ 2) := Module.Finite.of_basis (basis γ 2)
  rw [← isotropic_normQuadForm_iff, hasseMinkowski, EverywhereLocallyIsotropic, and_comm]
  refine and_congr ?_ (forall_congr' fun p => forall_congr' fun _ => ?_)
  · rw [(baseChange_normQuadForm_two_equivalent (K := ℝ) γ).isotropic_iff]
    exact isotropic_quatWeights_iff_hilbertSym (Rat.cast_ne_zero.2 h0) (Rat.cast_ne_zero.2 h1)
  · rw [(baseChange_normQuadForm_two_equivalent (K := ℚ_[p]) γ).isotropic_iff]
    exact isotropic_quatWeights_iff_hilbertSym (Rat.cast_ne_zero.2 h0) (Rat.cast_ne_zero.2 h1)

/-- Explicit real-signature form at `k = 2`: `ParamTower γ 2` splits over `ℚ` iff at least one
parameter is positive and every local `p`-adic Hilbert symbol `(γ 0, γ 1)_(ℚ_[p]) = 1`. -/
theorem exists_normSq_eq_zero_two_iff_real_and_padic {γ : ℕ → ℚ} (h0 : γ 0 ≠ 0) (h1 : γ 1 ≠ 0) :
    (∃ x : ParamTower γ 2, x ≠ 0 ∧ normSq x = 0) ↔
      (0 < γ 0 ∨ 0 < γ 1) ∧
        ∀ (p : ℕ) [Fact p.Prime], hilbertSym (γ 0 : ℚ_[p]) (γ 1 : ℚ_[p]) = 1 := by
  rw [exists_normSq_eq_zero_two_iff_local h0 h1]
  refine and_congr_left fun _ => ?_
  rw [hilbertSym_real_eq (Rat.cast_ne_zero.2 h0) (Rat.cast_ne_zero.2 h1)]
  have hpos : (0 < (γ 0 : ℝ) ∨ 0 < (γ 1 : ℝ)) ↔ (0 < γ 0 ∨ 0 < γ 1) := by
    simp only [Rat.cast_pos]
  by_cases h : 0 < (γ 0 : ℝ) ∨ 0 < (γ 1 : ℝ)
  · rw [ite_eq_left h]
    exact ⟨fun _ => hpos.1 h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun heq => by norm_num at heq, fun hr => absurd (hpos.2 hr) h⟩

/-- At level `k = 2`, `ParamTower γ 2` over `ℚ` has nonzero zero divisors iff it splits locally
at `ℝ` and every prime `p`. -/
theorem exists_mul_eq_zero_two_iff_local {γ : ℕ → ℚ} (h0 : γ 0 ≠ 0) (h1 : γ 1 ≠ 0) :
    (∃ x y : ParamTower γ 2, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ↔
      hilbertSym (γ 0 : ℝ) (γ 1 : ℝ) = 1 ∧
        ∀ (p : ℕ) [Fact p.Prime], hilbertSym (γ 0 : ℚ_[p]) (γ 1 : ℚ_[p]) = 1 :=
  exists_mul_eq_zero_two_iff_normSq_eq_zero.trans (exists_normSq_eq_zero_two_iff_local h0 h1)

/-- **Hilbert-reciprocity sharpening at level `k = 2`**: when every finite `p`-adic Hilbert symbol
`(γ 0, γ 1)_(ℚ_[p]) = 1`, `HasseMinkowski.hilbertReciprocity` forces `(γ 0, γ 1)_ℝ = 1`
automatically, so the finite `p`-adic splitting conditions alone characterize rational isotropy. -/
theorem exists_normSq_eq_zero_two_iff_padic {γ : ℕ → ℚ} (h0 : γ 0 ≠ 0) (h1 : γ 1 ≠ 0) :
    (∃ x : ParamTower γ 2, x ≠ 0 ∧ normSq x = 0) ↔
      ∀ (p : ℕ) [Fact p.Prime], hilbertSym (γ 0 : ℚ_[p]) (γ 1 : ℚ_[p]) = 1 := by
  rw [exists_normSq_eq_zero_two_iff_local h0 h1]
  refine ⟨fun h => h.2, fun hp => ⟨?_, hp⟩⟩
  have hrec := HasseMinkowski.hilbertReciprocity (γ 0) (γ 1) h0 h1
  have hfin : (∏ᶠ p : Nat.Primes, hilbertSym (γ 0 : ℚ_[p]) (γ 1 : ℚ_[p])) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun p => ?_
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    exact hp (p : ℕ)
  rw [hfin, one_mul] at hrec
  exact hrec

/-- The bit vector with a single bit set at position `i < k`. -/
private def singleBit (k i : ℕ) : BitVec k := BitVec.ofNat k (2 ^ i)

private theorem weight_singleBit {R : Type u} [CommRing R] (γ : ℕ → R) :
    ∀ (k i : ℕ), i < k → weight γ k (singleBit k i) = -γ i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · have hmsb : (singleBit (k + 1) i).msb = false := by
        rw [singleBit, BitVec.msb_eq_decide]
        have hlt2 : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt
        have hlt3 : 2 ^ i < 2 ^ (k + 1) := by
          calc 2 ^ i < 2 ^ k := hlt2
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt3, decide_eq_false_iff_not, not_le]
        exact hlt2
      have hsw : (singleBit (k + 1) i).setWidth k = singleBit k i := by
        apply BitVec.eq_of_toNat_eq
        have hlt2 : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt
        have hlt3 : 2 ^ i < 2 ^ (k + 1) := lt_trans hlt2 (Nat.pow_lt_pow_right (by norm_num)
          (Nat.lt_succ_self k))
        simp only [singleBit, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]
      rw [weight_of_not_msb hmsb, hsw, weight_singleBit γ k i hlt]
    · have hmsb : (singleBit (i + 1) i).msb = true := by
        rw [singleBit, BitVec.msb_eq_decide]
        have hlt3 : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt3, Nat.add_sub_cancel,
          decide_eq_true_eq, le_refl]
      have hsw : (singleBit (i + 1) i).setWidth i = 0#i := by
        apply BitVec.eq_of_toNat_eq
        have hlt3 : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i)
        rw [singleBit, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt3,
          Nat.mod_self, BitVec.toNat_ofNat, Nat.zero_mod]
      rw [weight_of_msb hmsb, hsw, weight_zero, mul_one]

private theorem weight_pos_of_forall_neg {γ : ℕ → ℚ} :
    ∀ (k : ℕ), (∀ i < k, γ i < 0) → ∀ p : BitVec k, 0 < weight γ k p
  | 0, _, _ => by rw [weight]; norm_num
  | k + 1, h, p => by
    have ih := weight_pos_of_forall_neg k (fun i hi => h i (Nat.lt_succ_of_lt hi)) (p.setWidth k)
    cases hm : p.msb
    · rw [weight_of_not_msb hm]
      exact ih
    · rw [weight_of_msb hm]
      exact mul_pos (neg_pos.2 (h k (Nat.lt_succ_self k))) ih

private theorem normSq_e (γ : ℕ → ℚ) (k : ℕ) (p : BitVec k) :
    normSq (e γ k p) = weight γ k p := by
  rw [normSq_eq_sum_repr]
  have hterm : ∀ q : BitVec k,
      weight γ k q * (basis γ k).repr (e γ k p) q ^ 2 =
        if q = p then weight γ k p else 0 := fun q => by
    rw [← basis_apply, Module.Basis.repr_self]
    by_cases hqp : q = p
    · subst hqp
      simp only [Finsupp.single_eq_same, one_pow, mul_one, ↓reduceIte]
    · rw [Finsupp.single_apply, ite_eq_right hqp, zero_pow (by norm_num), mul_zero,
        ite_eq_right hqp]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem card_bitVec_eq (k : ℕ) : Fintype.card (BitVec k) = 2 ^ k :=
  (Fintype.card_congr (show BitVec k ≃ Fin (2 ^ k) from
    ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩)).trans
    (Fintype.card_fin _)

private theorem finrank_paramTower (γ : ℕ → ℚ) (k : ℕ) :
    finrank ℚ (ParamTower γ k) = 2 ^ k := by
  rw [Module.finrank_eq_card_basis (basis γ k), card_bitVec_eq]

/-- **Levels `k ≥ 3` Meyer criterion over `ℚ` (unconditional)**: for every `k ≥ 3` and every
rational sequence `γ : ℕ → ℚ`, `ParamTower γ k` has a nonzero norm-zero element if and only if
some `i < k` satisfies `0 ≤ γ i`. -/
theorem exists_normSq_eq_zero_of_three_le_iff {k : ℕ} (hk : 3 ≤ k) (γ : ℕ → ℚ) :
    (∃ x : ParamTower γ k, x ≠ 0 ∧ normSq x = 0) ↔ ∃ i < k, 0 ≤ γ i := by
  constructor
  · rintro ⟨x, hx, h0⟩
    by_contra hneg
    push Not at hneg
    have hw : ∀ p : BitVec k, 0 < weight γ k p := weight_pos_of_forall_neg k hneg
    have hnz : ∃ p : BitVec k, (basis γ k).repr x p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx ((basis γ k).repr.injective (Finsupp.ext fun p => by
        rw [hall p, map_zero, zero_apply]))
    obtain ⟨p₀, hp₀⟩ := hnz
    have hnonneg : ∀ p ∈ (Finset.univ : Finset (BitVec k)),
        0 ≤ weight γ k p * (basis γ k).repr x p ^ 2 := fun p _ =>
      mul_nonneg (hw p).le (sq_nonneg _)
    have hpos : 0 < weight γ k p₀ * (basis γ k).repr x p₀ ^ 2 :=
      mul_pos (hw p₀) (sq_pos_of_ne_zero hp₀)
    have hsum : 0 < ∑ p : BitVec k, weight γ k p * (basis γ k).repr x p ^ 2 :=
      Finset.sum_pos' hnonneg ⟨p₀, Finset.mem_univ p₀, hpos⟩
    rw [← normSq_eq_sum_repr] at hsum
    linarith
  · rintro ⟨i, hik, hi⟩
    rcases eq_or_lt_of_le hi with hzero | hpos
    · refine ⟨e γ k (singleBit k i), ?_, ?_⟩
      · rw [← basis_apply]
        exact (basis γ k).ne_zero _
      · rw [normSq_e, weight_singleBit γ k i hik, ← hzero, neg_zero]
    · rw [← isotropic_normQuadForm_iff]
      have : FiniteDimensional ℚ (ParamTower γ k) := Module.Finite.of_basis (basis γ k)
      have hrank : 5 ≤ finrank ℚ (ParamTower γ k) := by
        rw [finrank_paramTower]
        calc 5 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hind : Indefinite (QuadraticForm.baseChange ℝ (normQuadForm γ k)) := by
        refine ⟨⟨(1 : ℝ) ⊗ₜ[ℚ] e γ k (singleBit k i), ?_⟩, ⟨(1 : ℝ) ⊗ₜ[ℚ] e γ k 0#k, ?_⟩⟩
        · rw [QuadraticForm.baseChange_tmul, mul_one, normQuadForm_apply, normSq_e,
            weight_singleBit γ k i hik, Algebra.smul_def, mul_one, eq_ratCast, Rat.cast_neg]
          exact neg_lt_zero.2 (Rat.cast_pos.2 hpos)
        · rw [QuadraticForm.baseChange_tmul, mul_one, normQuadForm_apply, normSq_e,
            weight_zero, Algebra.smul_def, mul_one, eq_ratCast, Rat.cast_one]
          norm_num
      exact meyer (normQuadForm γ k) hrank hind

/-- **Levels `k ≥ 3` Meyer criterion over `ℚ` (nondegenerate parameters)**: when `∀ i < k, γ i ≠ 0`,
`ParamTower γ k` has a nonzero norm-zero element if and only if some `i < k` satisfies `0 < γ i`. -/
theorem exists_normSq_eq_zero_of_three_le_iff_pos {k : ℕ} (hk : 3 ≤ k) {γ : ℕ → ℚ}
    (hγ : ∀ i < k, γ i ≠ 0) :
    (∃ x : ParamTower γ k, x ≠ 0 ∧ normSq x = 0) ↔ ∃ i < k, 0 < γ i := by
  rw [exists_normSq_eq_zero_of_three_le_iff hk γ]
  refine ⟨fun ⟨i, hik, hle⟩ => ⟨i, hik, lt_of_le_of_ne hle (hγ i hik).symm⟩,
    fun ⟨i, hik, hlt⟩ => ⟨i, hik, hlt.le⟩⟩

/-- **Level `k = 3` octonion zero-divisor criterion over `ℚ`**: for nondegenerate parameters
`γ 0, γ 1, γ 2 ≠ 0`, `ParamTower γ 3` has nonzero zero divisors iff some `γ i > 0`. -/
theorem exists_mul_eq_zero_three_iff {γ : ℕ → ℚ} (hγ : ∀ i < 3, γ i ≠ 0) :
    (∃ x y : ParamTower γ 3, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ↔ ∃ i < 3, 0 < γ i :=
  exists_mul_eq_zero_three_iff_normSq_eq_zero.trans
    (exists_normSq_eq_zero_of_three_le_iff_pos le_rfl hγ)

end RationalSplitting

end ParamTower

end CayleyDickson
