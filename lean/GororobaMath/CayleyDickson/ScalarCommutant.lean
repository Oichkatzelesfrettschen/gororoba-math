/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AssociatorPhase
public import GororobaMath.CayleyDickson.BasisExt
public import GororobaMath.CayleyDickson.Quaternion
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic

/-!
# The commutant of the basis left multiplications

Convention: `Tower R k` is the `k`-fold Cayley-Dickson double of `GororobaMath.CayleyDickson.Tower`
over a commutative ring `R` whose star is the identity (`TrivialStar R`), with the basis
`Tower.e R k p` indexed by `p : BitVec k` (top bit outermost) and `R`-linear left and right
multiplications `Tower.mulLeft` and `Tower.mulRight`.

An `R`-linear endomorphism `f` of `Tower R k` commutes with all basis left multiplications
`mulLeft R k (e R k i)` if and only if `f = mulRight R k (f 1)` and `f 1` lies in the right
nucleus (`Tower.commutes_mulLeft_e_iff`). For every level `k ≥ 3` and every nonzero index
`x : BitVec k`, splitting `x` by its top bit yields basis indices `a, b : BitVec k` with
`assocPhase a b x = true`, hence `assocCoeff R a x b = ±2`. Isolating coordinates by XOR
(paralleling `Tower.mem_assocSpace_e_iff`), every coordinate of `f 1` off index zero vanishes
when `2` is left-regular in `R`, forcing `f 1 = c • 1` and `f = c • LinearMap.id`.

## Main results

* `Tower.exists_assocPhase_eq_true`: for `k ≥ 3` and `x ≠ 0#k`, there exist `a, b : BitVec k` with
  `assocPhase a b x = true`.
* `Tower.exists_assocCoeff_pm_two`: for `k ≥ 3` and `x ≠ 0#k`, there exist `a, b : BitVec k` with
  `assocCoeff R a x b = 2 ∨ assocCoeff R a x b = -2`.
* `Tower.commutes_mulLeft_e_iff_exists_smul_id` and
  `Tower.commutes_mulLeft_comp_iff_exists_smul_id`: for `k ≥ 3` and `IsLeftRegular (2 : R)`, an
  endomorphism commutes with all basis left multiplications iff it is a scalar multiple of the
  identity.
* `Tower.commutes_mulLeft_rat_iff`: the specialization to `ℚ` for all `k ≥ 3`.
* `Tower.quaternion_nonscalar_commutant`: control at `k = 2` over `ℚ`, where right multiplication
  by `e ℚ 2 1#2` commutes with all basis left multiplications and is not scalar.
* `Tower.charTwo_nonscalar_commutant` and `Tower.zmodTwo_nonscalar_commutant`: control in
  characteristic two (`ZMod 2`, `k ≥ 3`), where right multiplication by `e (ZMod 2) k 1#k` commutes
  with all basis left multiplications and is not scalar.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

section Witnesses

private theorem one_index_ne_zero {n : ℕ} (hn : 1 ≤ n) : (1#n : BitVec n) ≠ 0#n := by
  have h : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  intro he
  have ht := congrArg BitVec.toNat he
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht

private theorem exists_other_index {n : ℕ} (hn : 2 ≤ n) (r : BitVec n) :
    ∃ i : BitVec n, i ≠ 0#n ∧ i ≠ r := by
  by_cases h : 1#n = r
  · subst r
    have h2 : 2 < 2 ^ n :=
      lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn)
    have h1 : 1 < 2 ^ n := by omega
    refine ⟨2#n, ?_, ?_⟩ <;> intro he <;>
      have ht := congrArg BitVec.toNat he <;>
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1] at ht
  · exact ⟨1#n, one_index_ne_zero (by omega), h⟩

/-- At every level `k ≥ 3` and every nonzero index `x : BitVec k`, there exist basis indices `a`
and `b` whose associator phase at `x` is `true`. Splitting `x = BitVec.cons X r` by its top bit:
for `X = false`, take low pure `i ≠ r` and high `0`; for `X = true`, take two distinct low pure
indices `i, j` with `i = r` when `r ≠ 0`. -/
theorem exists_assocPhase_eq_true {k : ℕ} (hk : 3 ≤ k) {x : BitVec k} (hx : x ≠ 0#k) :
    ∃ a b : BitVec k, assocPhase a b x = true := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨X, r, rfl⟩ : ∃ X r, x = BitVec.cons X r :=
    ⟨_, _, (BitVec.cons_msb_setWidth x).symm⟩
  cases X
  · have hr : r ≠ 0#n := cons_false_ne_zero hx
    obtain ⟨i, hi0, hir⟩ := exists_other_index hn r
    refine ⟨BitVec.cons false i, BitVec.cons true 0#n, ?_⟩
    rw [assocPhase_cons, assocPhase_eq_false_of_degenerate (Or.inr (Or.inl rfl))]
    simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false, BitVec.zero_xor,
      commPhase_eq]
    simp [hi0, hr, hir]
  · obtain ⟨i, hi, hir⟩ : ∃ i : BitVec n, i ≠ 0#n ∧ (r = 0#n ∨ i = r) := by
      by_cases hr : r = 0#n
      · exact ⟨1#n, one_index_ne_zero (by omega), Or.inl hr⟩
      · exact ⟨r, hr, Or.inr rfl⟩
    obtain ⟨j, hj, hji⟩ := exists_other_index hn i
    have hp : assocPhase i j r = false :=
      assocPhase_eq_false_of_dependent (by tauto)
    refine ⟨BitVec.cons false i, BitVec.cons false j, ?_⟩
    rw [assocPhase_cons, hp, commPhase_xor_triple, pairCoeff_eq_true hi hj hji.symm]
    rfl

end Witnesses

section Commutant

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]

omit [StarRing R] [TrivialStar R] in
/-- When `assocPhase a b x = true`, the associator coefficient `assocCoeff R a x b` is `±2`. -/
theorem assocCoeff_eq_two_or_neg_two_of_assocPhase {k : ℕ} {a b x : BitVec k}
    (h : assocPhase a b x = true) :
    assocCoeff R a x b = 2 ∨ assocCoeff R a x b = -2 := by
  unfold assocCoeff
  unfold assocPhase associates at h
  generalize (negSign k a b ^^ negSign k (a ^^^ b) x) = s at h ⊢
  generalize (negSign k b x ^^ negSign k a (b ^^^ x)) = t at h ⊢
  cases s <;> cases t
  · simp at h
  · left
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · right
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  · simp at h

omit [StarRing R] [TrivialStar R] in
/-- At every level `k ≥ 3` and every nonzero index `x : BitVec k`, there exist basis indices `a`
and `b` with `assocPhase a b x = true` and `assocCoeff R a x b = ±2`. -/
theorem exists_assocCoeff_pm_two {k : ℕ} (hk : 3 ≤ k) {x : BitVec k} (hx : x ≠ 0#k) :
    ∃ a b : BitVec k, assocPhase a b x = true ∧
      (assocCoeff R a x b = 2 ∨ assocCoeff R a x b = -2) := by
  obtain ⟨a, b, hab⟩ := exists_assocPhase_eq_true hk hx
  exact ⟨a, b, hab, assocCoeff_eq_two_or_neg_two_of_assocPhase hab⟩

variable (R) in
/-- The right associator `u ↦ (a * b) * u - a * (b * u)` as an `R`-linear map of `u`. -/
def rightAssociatorMap (k : ℕ) (a b : Tower R k) : Tower R k →ₗ[R] Tower R k :=
  mulLeft R k (a * b) - mulLeft R k a ∘ₗ mulLeft R k b

theorem rightAssociatorMap_e {k : ℕ} (a b c : BitVec k) :
    rightAssociatorMap R k (e R k a) (e R k b) (e R k c) =
      assocCoeff R a c b • e R k (a ^^^ b ^^^ c) := by
  have h : rightAssociatorMap R k (e R k a) (e R k b) (e R k c) =
      associatorMap R k (e R k a) (e R k c) (e R k b) := rfl
  rw [h, associatorMap_e]

/-- XOR isolation for the right associator map, paralleling `Tower.repr_associatorMap`. -/
theorem repr_rightAssociatorMap {k : ℕ} (a b x : BitVec k) (u : Tower R k) :
    (basis R k).repr (rightAssociatorMap R k (e R k a) (e R k b) u) (a ^^^ b ^^^ x) =
      assocCoeff R a x b * (basis R k).repr u x := by
  let f : Tower R k →ₗ[R] R :=
    (basis R k).coord (a ^^^ b ^^^ x) ∘ₗ rightAssociatorMap R k (e R k a) (e R k b)
  let g : Tower R k →ₗ[R] R := assocCoeff R a x b • (basis R k).coord x
  have hfg : f = g := by
    refine (basis R k).ext fun z => ?_
    simp only [f, g, LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      basis_apply, rightAssociatorMap_e, map_smul, repr_e, smul_eq_mul]
    have hiff : a ^^^ b ^^^ z = a ^^^ b ^^^ x ↔ z = x := by
      constructor
      · intro h
        have := congrArg (fun v => (a ^^^ b) ^^^ v) h
        simpa only [xor_xor_cancel_left] using this
      · rintro rfl
        rfl
    by_cases hz : z = x
    · subst hz
      simp
    · simp [hiff, hz]
  have := LinearMap.congr_fun hfg u
  simpa [f, g] using this

/-- Every element of the right nucleus at level `k ≥ 3` is a scalar multiple of `1`, when `2` is
left-regular in `R`. -/
theorem eq_smul_one_of_right_assoc (h2 : IsLeftRegular (2 : R)) {k : ℕ} (hk : 3 ≤ k)
    {u : Tower R k} (ha : ∀ x y : Tower R k, (x * y) * u = x * (y * u)) :
    u = ((basis R k).repr u 0#k) • (1 : Tower R k) := by
  apply (basis R k).repr.injective
  ext x
  by_cases hx : x = 0#k
  · subst hx
    rw [map_smul, ← e_zero (R := R) k, Finsupp.smul_apply, repr_e]
    simp
  · obtain ⟨a, b, hab⟩ := exists_assocPhase_eq_true hk hx
    have hzero : rightAssociatorMap R k (e R k a) (e R k b) u = 0 := by
      simp only [rightAssociatorMap, LinearMap.sub_apply, LinearMap.comp_apply, mulLeft_apply]
      exact sub_eq_zero.2 (ha (e R k a) (e R k b))
    have hrepr := repr_rightAssociatorMap a b x u
    rw [hzero, map_zero, Finsupp.zero_apply] at hrepr
    have hmul : assocCoeff R a x b * (basis R k).repr u x = 0 := hrepr.symm
    rw [assocCoeff_mul_eq_zero_iff h2] at hmul
    have hna : associates a x b ≠ true := by
      intro ht
      unfold assocPhase at hab
      rw [ht] at hab
      simp at hab
    have hux : (basis R k).repr u x = 0 := hmul.resolve_left hna
    rw [hux, map_smul, ← e_zero (R := R) k, Finsupp.smul_apply, repr_e]
    simp [Ne.symm hx]

/-- At every level `k ≥ 3`, when `2` is left-regular in `R`, an `R`-linear endomorphism commutes
with all basis left multiplications iff it is a scalar multiple of the identity. -/
theorem commutes_mulLeft_e_iff_exists_smul_id (h2 : IsLeftRegular (2 : R)) {k : ℕ} (hk : 3 ≤ k)
    (f : Tower R k →ₗ[R] Tower R k) :
    (∀ i y, f (e R k i * y) = e R k i * f y) ↔ ∃ c : R, f = c • LinearMap.id := by
  constructor
  · intro h
    obtain ⟨hf, ha⟩ := (commutes_mulLeft_e_iff f).1 h
    refine ⟨(basis R k).repr (f 1) 0#k, ?_⟩
    have hu := eq_smul_one_of_right_assoc h2 hk ha
    refine hf.trans (LinearMap.ext fun y => ?_)
    rw [mulRight_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact (congrArg (y * ·) hu).trans (by rw [mul_smul_comm', mul_one])
  · rintro ⟨c, rfl⟩ i y
    simp only [LinearMap.smul_apply, LinearMap.id_apply, mul_smul_comm']

/-- Operator-composition form of `commutes_mulLeft_e_iff_exists_smul_id`. -/
theorem commutes_mulLeft_comp_iff_exists_smul_id (h2 : IsLeftRegular (2 : R)) {k : ℕ}
    (hk : 3 ≤ k) (f : Tower R k →ₗ[R] Tower R k) :
    (∀ i, f ∘ₗ mulLeft R k (e R k i) = mulLeft R k (e R k i) ∘ₗ f) ↔
      ∃ c : R, f = c • LinearMap.id := by
  rw [← commutes_mulLeft_e_iff_exists_smul_id h2 hk]
  exact ⟨fun h i => LinearMap.congr_fun (h i), fun h i => LinearMap.ext (h i)⟩

/-- Over `ℚ`, at every level `k ≥ 3`, the endomorphisms commuting with all basis left
multiplications are precisely the scalar multiples of the identity. -/
theorem commutes_mulLeft_rat_iff {k : ℕ} (hk : 3 ≤ k) (f : Tower ℚ k →ₗ[ℚ] Tower ℚ k) :
    (∀ i, f ∘ₗ mulLeft ℚ k (e ℚ k i) = mulLeft ℚ k (e ℚ k i) ∘ₗ f) ↔
      ∃ c : ℚ, f = c • LinearMap.id :=
  commutes_mulLeft_comp_iff_exists_smul_id
    (fun _ _ h => mul_left_cancel₀ two_ne_zero h) hk f

end Commutant

section Controls

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]

/-- Right multiplication by a basis element of nonzero index is nonscalar over a nontrivial ring. -/
theorem mulRight_e_ne_smul_id [Nontrivial R] {k : ℕ} {p : BitVec k} (hp : p ≠ 0#k) :
    ¬ ∃ c : R, mulRight R k (e R k p) = c • LinearMap.id := by
  rintro ⟨c, hc⟩
  have h1 : (mulRight R k (e R k p)) 1 = (c • LinearMap.id : Tower R k →ₗ[R] Tower R k) 1 :=
    LinearMap.congr_fun hc 1
  simp only [mulRight_apply, one_mul, LinearMap.smul_apply, LinearMap.id_apply] at h1
  have hrepr := congrArg (fun z => (basis R k).repr z p) h1
  rw [repr_e, map_smul, ← e_zero (R := R) k, Finsupp.smul_apply, repr_e] at hrepr
  simp [Ne.symm hp] at hrepr

/-- Control at level `k = 2` (quaternions over `ℚ`): right multiplication by `e ℚ 2 1#2` commutes
with all basis left multiplications and is not a scalar map. -/
theorem quaternion_nonscalar_commutant :
    ∃ f : Tower ℚ 2 →ₗ[ℚ] Tower ℚ 2,
      (∀ i, f ∘ₗ mulLeft ℚ 2 (e ℚ 2 i) = mulLeft ℚ 2 (e ℚ 2 i) ∘ₗ f) ∧
        ¬ ∃ c : ℚ, f = c • LinearMap.id := by
  refine ⟨mulRight ℚ 2 (e ℚ 2 1#2), fun i => ?_,
    mulRight_e_ne_smul_id (by decide : (1#2 : BitVec 2) ≠ 0#2)⟩
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, mulLeft_apply, mulRight_apply, mul_assoc_two]

/-- Control in characteristic two: at every level `k ≥ 1`, right multiplication by `e R k 1#k`
commutes with all basis left multiplications and is not a scalar map. -/
theorem charTwo_nonscalar_commutant [Nontrivial R] [CharP R 2] {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : Tower R k →ₗ[R] Tower R k,
      (∀ i, f ∘ₗ mulLeft R k (e R k i) = mulLeft R k (e R k i) ∘ₗ f) ∧
        ¬ ∃ c : R, f = c • LinearMap.id := by
  have h10 := one_index_ne_zero hk
  refine ⟨mulRight R k (e R k 1#k), fun i => ?_, mulRight_e_ne_smul_id h10⟩
  refine (basis R k).ext fun j => ?_
  simp only [LinearMap.comp_apply, mulLeft_apply, mulRight_apply, basis_apply]
  rw [e_mul_e_mul_e]
  have hneg : ∀ z : Tower R k, -z = z := fun z => by
    have h1 : (-1 : R) = 1 := CharTwo.neg_eq (1 : R)
    calc
      -z = (-1 : R) • z := (neg_one_smul R z).symm
      _ = (1 : R) • z := by rw [h1]
      _ = z := one_smul R z
  split_ifs
  · exact (hneg _).symm
  · rfl

local instance instStarRingZModTwo : StarRing (ZMod 2) := starRingOfComm
local instance : TrivialStar (ZMod 2) := ⟨fun _ => rfl⟩

/-- Control over `ZMod 2` at every level `k ≥ 3`: right multiplication by `e (ZMod 2) k 1#k`
commutes with all basis left multiplications and is not a scalar map. -/
theorem zmodTwo_nonscalar_commutant {k : ℕ} (hk : 3 ≤ k) :
    ∃ f : Tower (ZMod 2) k →ₗ[ZMod 2] Tower (ZMod 2) k,
      (∀ i, f ∘ₗ mulLeft (ZMod 2) k (e (ZMod 2) k i) =
        mulLeft (ZMod 2) k (e (ZMod 2) k i) ∘ₗ f) ∧
        ¬ ∃ c : ZMod 2, f = c • LinearMap.id :=
  charTwo_nonscalar_commutant (R := ZMod 2) (k := k) (by omega)

end Controls

end Tower

end CayleyDickson
