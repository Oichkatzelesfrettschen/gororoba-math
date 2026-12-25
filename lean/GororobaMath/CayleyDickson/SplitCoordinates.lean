/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DoublyPureDeterminant
public import GororobaMath.CayleyDickson.StiefelSupport
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The cofactor polynomial in split coordinates

Let `f` be the cofactor polynomial of level `k + 1` and `ι` a square root of `-1` in a field `K`. A
vector `z` of level `k + 1` without a coordinate at `0` has two halves `p`, `q` on the nonzero
indices of level `k` and the coordinate `t` of the newest unit. In the split coordinates
`a = p + ι q`, `b = p - ι q` the sum of squares is `t² + a · b`, and `f` becomes a polynomial
`splitCofactor` in `t` over the polynomials in `a` and `b`.

## Main results

* `Tower.splitCofactor_comp_neg`: it is even or odd in `t`.
* `Tower.splitCofactor_swap`: exchanging `a` with `b` and `t` with `-t` changes it by a sign.
* `Tower.splitCofactor_coeff_zero`: at `t = 0` it is `± (a · b) f'(a) f'(b)`, `f'` the cofactor
  polynomial of level `k`.
* `Tower.isUnit_leadingCoeff_splitCofactor`: its leading coefficient in `t` is a unit.
* `Tower.exists_eigenvector_of_splitCofactor_eq_zero`: at a root `t` the square of left
  multiplication by the vector with `t` replaced by `0` has the eigenvalue `t²`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

open Matrix MvPolynomial

section Vector

variable {K : Type u} [Field K] {T : Type*} [CommRing T] [Algebra K T] {k : ℕ}

/-- The vector of level `k + 1` with the split coordinates `a`, `b`, `t`. -/
def splitVector (ι : K) (a b : NonzeroIndex k → T) (t : T) (m : BitVec (k + 1)) : T :=
  if h : m.setWidth k = 0#k then if m.msb then t else 0
  else if m.msb then (-(2 : K)⁻¹ * ι) • (a ⟨m.setWidth k, h⟩ - b ⟨m.setWidth k, h⟩)
    else (2 : K)⁻¹ • (a ⟨m.setWidth k, h⟩ + b ⟨m.setWidth k, h⟩)

theorem splitVector_zero (ι : K) (a b : NonzeroIndex k → T) (t : T) :
    splitVector ι a b t 0#(k + 1) = 0 := by
  simp [splitVector]

theorem splitVector_cons_zero (ι : K) (a b : NonzeroIndex k → T) (t : T) (s : Bool) :
    splitVector ι a b t (BitVec.cons s 0#k) = if s then t else 0 := by
  simp [splitVector]

theorem splitVector_cons (ι : K) (a b : NonzeroIndex k → T) (t : T) (s : Bool)
    (i : NonzeroIndex k) : splitVector ι a b t (BitVec.cons s i.1) =
      if s then (-(2 : K)⁻¹ * ι) • (a i - b i) else (2 : K)⁻¹ • (a i + b i) := by
  simp [splitVector, i.2]

theorem map_splitVector {T' : Type*} [CommRing T'] [Algebra K T'] (φ : T →ₐ[K] T') (ι : K)
    (a b : NonzeroIndex k → T) (t : T) (m : BitVec (k + 1)) :
    φ (splitVector ι a b t m) = splitVector ι (φ ∘ a) (φ ∘ b) (φ t) m := by
  unfold splitVector
  split_ifs <;> simp

theorem exists_cons (m : BitVec (k + 1)) : ∃ (s : Bool) (i : BitVec k), m = BitVec.cons s i :=
  ⟨m.msb, m.setWidth k, (BitVec.cons_msb_setWidth m).symm⟩

theorem sum_bitVec_succ {M : Type*} [AddCommMonoid M] (g : BitVec (k + 1) → M) :
    ∑ m, g m = ∑ i, g (BitVec.cons false i) + ∑ i, g (BitVec.cons true i) := by
  rw [← (sumEquiv k).sum_comp, Fintype.sum_sum_type]
  rfl

theorem sum_eq_zero_add_sum_nonzero {M : Type*} [AddCommMonoid M] (g : BitVec k → M) :
    ∑ m, g m = g 0#k + ∑ i : NonzeroIndex k, g i.1 := by
  rw [← (borderEquiv k).sum_comp, Fintype.sum_sum_type]
  simp

/-- The sum of squares in split coordinates. -/
theorem sum_splitVector_sq (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1) (a b : NonzeroIndex k → T)
    (t : T) : ∑ m, splitVector ι a b t m * splitVector ι a b t m = t ^ 2 + ∑ i, a i * b i := by
  rw [sum_bitVec_succ, sum_eq_zero_add_sum_nonzero, sum_eq_zero_add_sum_nonzero]
  simp only [splitVector_cons_zero, splitVector_cons]
  have h : ∀ i, (2 : K)⁻¹ • (a i + b i) * (2 : K)⁻¹ • (a i + b i) +
      (-(2 : K)⁻¹ * ι) • (a i - b i) * (-(2 : K)⁻¹ * ι) • (a i - b i) = a i * b i := fun i => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm,
      show -(2 : K)⁻¹ * ι * (-(2 : K)⁻¹ * ι) = (2 : K)⁻¹ * (2 : K)⁻¹ * (ι * ι) by ring, hι,
      show (2 : K)⁻¹ * (2 : K)⁻¹ * -1 = -((2 : K)⁻¹ * (2 : K)⁻¹) by ring, neg_smul,
      ← sub_eq_add_neg, ← smul_sub,
      show (a i + b i) * (a i + b i) - (a i - b i) * (a i - b i) = (2 * 2 : K) • (a i * b i) by
        rw [mul_smul, two_smul, two_smul]
        ring,
      smul_smul, show (2 : K)⁻¹ * (2 : K)⁻¹ * (2 * 2) = 1 by field_simp, one_smul]
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_zero, zero_add]
  rw [← add_assoc, add_comm _ (t * t), add_assoc, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ => h i, sq]

end Vector

section Element

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- The element of level `k` with given coordinates. -/
noncomputable def ofVector (z : BitVec k → K) : Tower K k :=
  (basis K k).repr.symm (Finsupp.equivFunOnFinite.symm z)

omit [TrivialStar K] in
theorem repr_ofVector (z : BitVec k → K) (b : BitVec k) :
    (basis K k).repr (ofVector z) b = z b := by
  simp [ofVector]

omit [TrivialStar K] in
theorem ofVector_repr (x : Tower K k) : ofVector (fun b => (basis K k).repr x b) = x :=
  (basis K k).ext_elem fun b => repr_ofVector _ b

/-- The matrix of left multiplication by a pure element is its own bordered matrix. -/
theorem borderedMatrix_self (z : BitVec k → K) (hz : z 0#k = 0) :
    borderedMatrix z z = LinearMap.toMatrix (basis K k) (basis K k) (mulLeft K k (ofVector z)) := by
  ext i j
  rw [toMatrix_mulLeft_apply, repr_mul_e, repr_ofVector]
  change borderedBV z z i j = _
  by_cases hij : i = j
  · rw [hij, borderedBV_self, BitVec.xor_self, hz, mul_zero]
  by_cases hi : i = 0#k
  · subst hi
    rw [borderedBV_zero_left _ _ (Ne.symm hij), BitVec.zero_xor, sign_self_of_ne (Ne.symm hij)]
    simp
  by_cases hj : j = 0#k
  · subst hj
    rw [borderedBV_zero_right _ _ hi, BitVec.xor_zero, sign_zero_right_eq_one]
    simp
  · exact borderedBV_of_ne _ _ hi hj hij

/-- The determinant of left multiplication by a pure element is the square of `Q f`. -/
theorem det_mulLeft_ofVector (hk : 2 ≤ k) (z : BitVec k → K) (hz : z 0#k = 0) :
    LinearMap.det (mulLeft K k (ofVector z)) =
      ((∑ e, z e * z e) * evalAt z (cofactorPolynomial k hk)) ^ 2 := by
  rw [← LinearMap.det_toMatrix (basis K k), ← borderedMatrix_self z hz, det_borderedMatrix,
    borderedPfaffian_eq hk z z hz]
  ring

omit [TrivialStar K] in
theorem repr_mk_cons_false (p q : Tower K k) (i : BitVec k) :
    (basis K (k + 1)).repr (mk p q) (BitVec.cons false i) = (basis K k).repr p i := by
  change (((((basis K k).prod (basis K k)).map (linearEquivProd (Tower K k) K).symm).reindex
    (sumEquiv k)).repr (CayleyDickson.mk p q)) (sumEquiv k (Sum.inl i)) = _
  rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, Module.Basis.prod_repr_inl]
  rfl

omit [TrivialStar K] in
theorem repr_mk_cons_true (p q : Tower K k) (i : BitVec k) :
    (basis K (k + 1)).repr (mk p q) (BitVec.cons true i) = (basis K k).repr q i := by
  change (((((basis K k).prod (basis K k)).map (linearEquivProd (Tower K k) K).symm).reindex
    (sumEquiv k)).repr (CayleyDickson.mk p q)) (sumEquiv k (Sum.inr i)) = _
  rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, Module.Basis.prod_repr_inr]
  rfl

omit [TrivialStar K] in
/-- The two halves of an element with given coordinates. -/
theorem ofVector_eq_mk (z : BitVec (k + 1) → K) :
    ofVector z = mk (ofVector fun i => z (BitVec.cons false i))
      (ofVector fun i => z (BitVec.cons true i)) := by
  refine (basis K (k + 1)).ext_elem fun b => ?_
  obtain ⟨s, i, rfl⟩ := exists_cons b
  cases s
  · rw [repr_mk_cons_false, repr_ofVector, repr_ofVector]
  · rw [repr_mk_cons_true, repr_ofVector, repr_ofVector]

end Element

section Point

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- The element of level `k + 1` with the split coordinates `a`, `b`, `t`. -/
noncomputable def splitElement (ι : K) (a b : NonzeroIndex k → K) (t : K) : Tower K (k + 1) :=
  ofVector (splitVector ι a b t)

omit [TrivialStar K] in
theorem splitElement_eq_add (ι : K) (a b : NonzeroIndex k → K) (t : K) :
    splitElement ι a b t = splitElement ι a b 0 + t • newest K k := by
  refine (basis K (k + 1)).ext_elem fun m => ?_
  rw [_root_.map_add, _root_.map_smul, _root_.add_apply, _root_.smul_apply, splitElement,
    splitElement, repr_ofVector, repr_ofVector, newest]
  obtain ⟨s, i, rfl⟩ := exists_cons m
  have h1 : (basis K k).repr (1 : Tower K k) = Finsupp.single 0#k 1 := by
    rw [← e_zero, ← basis_apply, Module.Basis.repr_self]
  cases s
  · rw [repr_mk_cons_false, _root_.map_zero, _root_.zero_apply, smul_zero, add_zero]
    by_cases hi : i = 0#k
    · rw [hi, splitVector_cons_zero, splitVector_cons_zero]
      rfl
    · exact (splitVector_cons ι a b t false ⟨i, hi⟩).trans
        (splitVector_cons ι a b 0 false ⟨i, hi⟩).symm
  · rw [repr_mk_cons_true, h1]
    by_cases hi : i = 0#k
    · rw [hi, splitVector_cons_zero, splitVector_cons_zero, Finsupp.single_eq_same]
      simp
    · rw [Finsupp.single_eq_of_ne hi, smul_zero, add_zero]
      exact (splitVector_cons ι a b t true ⟨i, hi⟩).trans
        (splitVector_cons ι a b 0 true ⟨i, hi⟩).symm

omit [TrivialStar K] in
theorem perp_splitElement (ι : K) (a b : NonzeroIndex k → K) : Perp (splitElement ι a b 0) := by
  rw [splitElement, ofVector_eq_mk, perp_iff_halves]
  constructor
  · rw [re_eq_repr_zero, repr_ofVector, splitVector_cons_zero]
    rfl
  · rw [re_eq_repr_zero, repr_ofVector, splitVector_cons_zero]
    rfl

/-- Multiplication by the newest unit turns `w + t s` into `-(w - t s)`. -/
theorem newest_mul_splitElement_mul (ι : K) (a b : NonzeroIndex k → K) (t : K)
    (v : Tower K (k + 1)) : newest K k * (splitElement ι a b t * v) =
      -(splitElement ι a b (-t) * (newest K k * v)) := by
  rw [splitElement_eq_add ι a b t, splitElement_eq_add ι a b (-t), add_mul, add_mul, mul_add,
    (perp_splitElement ι a b).mul_newest_mul, smul_mul_assoc', smul_mul_assoc', mul_smul_comm',
    newest_mul_newest_mul]
  module

/-- An eigenvector of the square of left multiplication, from an annihilator of `w + t s`. -/
theorem splitElement_mul_mul_of_mul_eq_zero (ι : K) (a b : NonzeroIndex k → K) (t : K)
    {v : Tower K (k + 1)} (hv : splitElement ι a b t * v = 0) :
    splitElement ι a b 0 * (splitElement ι a b 0 * v) = (t * t) • v := by
  have h1 : splitElement ι a b 0 * v = -(t • (newest K k * v)) := by
    rw [splitElement_eq_add, add_mul, smul_mul_assoc'] at hv
    exact eq_neg_of_add_eq_zero_left hv
  rw [h1, mul_neg, mul_smul_comm', (perp_splitElement ι a b).mul_newest_mul, h1, mul_neg,
    mul_smul_comm', newest_mul_newest_mul]
  module

theorem det_mulLeft_newest_ne_zero : LinearMap.det (mulLeft K (k + 1) (newest K k)) ≠ 0 := by
  have h := congrArg LinearMap.det (show mulLeft K (k + 1) (newest K k) ∘ₗ
    mulLeft K (k + 1) (newest K k) = (-1 : K) • LinearMap.id from
      LinearMap.ext fun v => (newest_mul_newest_mul v).trans (neg_one_smul K v).symm)
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at h
  intro h0
  rw [h0, mul_zero] at h
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h.symm

/-- The determinant is even in the coordinate of the newest unit. -/
theorem det_splitElement_neg (ι : K) (a b : NonzeroIndex k → K) (t : K) :
    LinearMap.det (mulLeft K (k + 1) (splitElement ι a b (-t))) =
      LinearMap.det (mulLeft K (k + 1) (splitElement ι a b t)) := by
  have h1 : mulLeft K (k + 1) (newest K k) ∘ₗ mulLeft K (k + 1) (splitElement ι a b t) =
      ((-1 : K) • mulLeft K (k + 1) (splitElement ι a b (-t))) ∘ₗ
        mulLeft K (k + 1) (newest K k) :=
    LinearMap.ext fun v => (newest_mul_splitElement_mul ι a b t v).trans (neg_one_smul K _).symm
  have h2 := congrArg LinearMap.det h1
  have h3 := det_mulLeft_newest_ne_zero (K := K) (k := k)
  have h4 : Even (Module.finrank K (Tower K (k + 1))) := by
    rw [finrank_eq, pow_succ]
    exact even_two.mul_left _
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_smul, h4.neg_one_pow, one_mul,
    mul_comm] at h2
  exact (mul_right_cancel₀ h3 h2).symm

/-- The reflection of the double as a linear equivalence. -/
def reflectEquiv (K : Type u) [Field K] [StarRing K] (k : ℕ) :
    Tower K (k + 1) ≃ₗ[K] Tower K (k + 1) where
  toFun := CayleyDickson.reflect
  map_add' := CayleyDickson.reflect_add
  map_smul' r x := by
    refine CayleyDickson.ext rfl ?_
    exact (smul_neg r x.im).symm
  invFun := CayleyDickson.reflect
  left_inv := CayleyDickson.reflect_reflect
  right_inv := CayleyDickson.reflect_reflect

omit [TrivialStar K] in
theorem ofVector_neg (z : BitVec k → K) : ofVector (fun b => -z b) = -ofVector z :=
  (basis K k).ext_elem fun b => by
    rw [repr_ofVector, _root_.map_neg, _root_.neg_apply, repr_ofVector]

omit [TrivialStar K] in
/-- Exchanging `a` with `b` and `t` with `-t` is the reflection of the double. -/
theorem splitElement_swap (ι : K) (a b : NonzeroIndex k → K) (t : K) :
    splitElement ι b a (-t) = reflectEquiv K k (splitElement ι a b t) := by
  rw [splitElement, splitElement, ofVector_eq_mk, ofVector_eq_mk (splitVector ι a b t)]
  change _ = mk (ofVector fun i => splitVector ι a b t (BitVec.cons false i))
    (-ofVector fun i => splitVector ι a b t (BitVec.cons true i))
  rw [← ofVector_neg]
  congr 2 <;> funext i <;> by_cases hi : i = 0#k
  · rw [hi, splitVector_cons_zero, splitVector_cons_zero]
    rfl
  · rw [splitVector_cons ι b a (-t) false ⟨i, hi⟩, splitVector_cons ι a b t false ⟨i, hi⟩]
    simp [add_comm]
  · rw [hi, splitVector_cons_zero, splitVector_cons_zero]
    rfl
  · rw [splitVector_cons ι b a (-t) true ⟨i, hi⟩, splitVector_cons ι a b t true ⟨i, hi⟩]
    simp only [ite_true, smul_eq_mul]
    ring

theorem det_splitElement_swap (ι : K) (a b : NonzeroIndex k → K) (t : K) :
    LinearMap.det (mulLeft K (k + 1) (splitElement ι b a (-t))) =
      LinearMap.det (mulLeft K (k + 1) (splitElement ι a b t)) := by
  rw [← LinearMap.det_conj (mulLeft K (k + 1) (splitElement ι a b t)) (reflectEquiv K k),
    splitElement_swap]
  congr 1
  refine LinearMap.ext fun v => ?_
  have h := CayleyDickson.reflect_mul (splitElement ι a b t) ((reflectEquiv K k).symm v)
  exact (h.trans (congrArg _ ((reflectEquiv K k).apply_symm_apply v))).symm

/-- The value of the cofactor polynomial at split coordinates. -/
noncomputable def splitValue (ι : K) (hk : 2 ≤ k + 1) (a b : NonzeroIndex k → K) (t : K) : K :=
  evalAt (splitVector ι a b t) (cofactorPolynomial (k + 1) hk)

theorem det_splitElement (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k + 1)
    (a b : NonzeroIndex k → K) (t : K) :
    LinearMap.det (mulLeft K (k + 1) (splitElement ι a b t)) =
      ((t ^ 2 + ∑ i, a i * b i) * splitValue ι hk a b t) ^ 2 := by
  rw [splitElement, det_mulLeft_ofVector hk _ (splitVector_zero ι a b t),
    sum_splitVector_sq h2 hι a b t, splitValue]

/-- At `t = 0` the determinant is that of a doubly pure element. -/
theorem splitValue_zero_sq (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k)
    (a b : NonzeroIndex k → K) :
    ((∑ i, a i * b i) * splitValue ι (by omega) a b 0) ^ 2 =
      ((∑ i, a i * b i) ^ 2 * aeval a (cofactorPolynomial k hk) *
        aeval b (cofactorPolynomial k hk)) ^ 2 := by
  have h1 := det_splitElement h2 hι (show 2 ≤ k + 1 by omega) a b 0
  rw [zero_pow two_ne_zero, zero_add] at h1
  rw [← h1, splitElement, ofVector_eq_mk]
  have hr : ∀ s : Bool, re k (ofVector fun i => splitVector ι a b 0 (BitVec.cons s i)) = 0 :=
    fun s => by
      rw [re_eq_repr_zero, repr_ofVector, splitVector_cons_zero]
      cases s <;> rfl
  rw [det_mulLeft_eq h2 ι hι hk (hr false) (hr true)]
  have hd : dot k (ofVector fun i => splitVector ι a b 0 (BitVec.cons false i))
      (ofVector fun i => splitVector ι a b 0 (BitVec.cons false i)) +
      dot k (ofVector fun i => splitVector ι a b 0 (BitVec.cons true i))
      (ofVector fun i => splitVector ι a b 0 (BitVec.cons true i)) = ∑ i, a i * b i := by
    have h := sum_splitVector_sq h2 hι a b 0
    rw [zero_pow two_ne_zero, zero_add, sum_bitVec_succ] at h
    rw [← h, dot_eq_sum_repr, dot_eq_sum_repr]
    simp only [repr_ofVector]
  have ha : evalAt (fun i => (basis K k).repr (ofVector fun i =>
      splitVector ι a b 0 (BitVec.cons false i)) i + ι * (basis K k).repr (ofVector fun i =>
      splitVector ι a b 0 (BitVec.cons true i)) i) (cofactorPolynomial k hk) =
      aeval a (cofactorPolynomial k hk) := by
    rw [evalAt, aeval_def]
    congr 1
    funext i
    rw [repr_ofVector, repr_ofVector, splitVector_cons, splitVector_cons]
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
    rw [show (2 : K)⁻¹ * (a i + b i) + ι * (-(2 : K)⁻¹ * ι * (a i - b i)) =
      (2 : K)⁻¹ * (a i + b i) - (2 : K)⁻¹ * (ι * ι) * (a i - b i) by ring, hι]
    field_simp
    ring
  have hb : evalAt (fun i => (basis K k).repr (ofVector fun i =>
      splitVector ι a b 0 (BitVec.cons false i)) i - ι * (basis K k).repr (ofVector fun i =>
      splitVector ι a b 0 (BitVec.cons true i)) i) (cofactorPolynomial k hk) =
      aeval b (cofactorPolynomial k hk) := by
    rw [evalAt, aeval_def]
    congr 1
    funext i
    rw [repr_ofVector, repr_ofVector, splitVector_cons, splitVector_cons]
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
    rw [show (2 : K)⁻¹ * (a i + b i) - ι * (-(2 : K)⁻¹ * ι * (a i - b i)) =
      (2 : K)⁻¹ * (a i + b i) + (2 : K)⁻¹ * (ι * ι) * (a i - b i) by ring, hι]
    field_simp
    ring
  rw [hd, ha, hb]
  ring

/-- At a root `t` of the cofactor polynomial the square of left multiplication by the vector with
newest coordinate `0` has the eigenvalue `t²`. -/
theorem exists_eigenvector_of_splitValue_eq_zero (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1)
    (hk : 2 ≤ k + 1) (a b : NonzeroIndex k → K) (t : K) (h : splitValue ι hk a b t = 0) :
    ∃ v : Tower K (k + 1), v ≠ 0 ∧
      splitElement ι a b 0 * (splitElement ι a b 0 * v) = (t * t) • v := by
  have h1 := det_splitElement h2 hι hk a b t
  rw [h, mul_zero, zero_pow two_ne_zero, LinearMap.det_eq_zero_iff_ker_ne_bot] at h1
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h1
  exact ⟨v, hv0, splitElement_mul_mul_of_mul_eq_zero ι a b t (LinearMap.mem_ker.1 hv)⟩

end Point

section Polynomial

variable {K : Type u} [Field K] {k : ℕ}

/-- The polynomials in the split coordinates `a` (left) and `b` (right). -/
abbrev SplitRing (K : Type u) [Field K] (k : ℕ) : Type u :=
  MvPolynomial (NonzeroIndex k ⊕ NonzeroIndex k) K

/-- The bilinear form `a · b`. -/
noncomputable def splitDot (K : Type u) [Field K] (k : ℕ) : SplitRing K k :=
  ∑ i, X (Sum.inl i) * X (Sum.inr i)

/-- The sum of squares `t² + a · b` as a polynomial in `t`. -/
noncomputable def splitNorm (K : Type u) [Field K] (k : ℕ) : Polynomial (SplitRing K k) :=
  Polynomial.X ^ 2 + Polynomial.C (splitDot K k)

/-- The generic vector in split coordinates. -/
noncomputable def splitGeneric (ι : K) : BitVec (k + 1) → Polynomial (SplitRing K k) :=
  splitVector ι (fun i => Polynomial.C (X (Sum.inl i))) (fun i => Polynomial.C (X (Sum.inr i)))
    Polynomial.X

/-- The cofactor polynomial of level `k + 1` in split coordinates. -/
noncomputable def splitCofactor (ι : K) (hk : 2 ≤ k + 1) : Polynomial (SplitRing K k) :=
  evalAt (splitGeneric ι) (cofactorPolynomial (k + 1) hk)

/-- Evaluation of the coefficients at `a` and `b`. -/
noncomputable def evalPair (a b : NonzeroIndex k → K) : SplitRing K k →ₐ[K] K :=
  aeval (Sum.elim a b)

/-- Evaluation at `a`, `b` and `t`. -/
noncomputable def evalSplit (a b : NonzeroIndex k → K) (t : K) :
    Polynomial (SplitRing K k) →ₐ[K] K :=
  (Polynomial.aeval t).comp (Polynomial.mapAlgHom (evalPair a b))

theorem evalSplit_apply (a b : NonzeroIndex k → K) (t : K) (P : Polynomial (SplitRing K k)) :
    evalSplit a b t P = (P.map (evalPair a b : SplitRing K k →+* K)).eval t := by
  simp [evalSplit, Polynomial.coe_aeval_eq_eval]

@[simp] theorem evalSplit_C (a b : NonzeroIndex k → K) (t : K) (r : SplitRing K k) :
    evalSplit a b t (Polynomial.C r) = evalPair a b r := by
  simp [evalSplit_apply]

@[simp] theorem evalSplit_X (a b : NonzeroIndex k → K) (t : K) :
    evalSplit a b t Polynomial.X = t := by
  simp [evalSplit_apply]

@[simp] theorem evalPair_inl (a b : NonzeroIndex k → K) (i : NonzeroIndex k) :
    evalPair a b (X (Sum.inl i)) = a i := by simp [evalPair]

@[simp] theorem evalPair_inr (a b : NonzeroIndex k → K) (i : NonzeroIndex k) :
    evalPair a b (X (Sum.inr i)) = b i := by simp [evalPair]

theorem evalPair_splitDot (a b : NonzeroIndex k → K) :
    evalPair a b (splitDot K k) = ∑ i, a i * b i := by simp [splitDot]

theorem evalSplit_splitNorm (a b : NonzeroIndex k → K) (t : K) :
    evalSplit a b t (splitNorm K k) = t ^ 2 + ∑ i, a i * b i := by
  simp [splitNorm, evalPair_splitDot]

theorem ext_evalPair [Infinite K] {r s : SplitRing K k}
    (h : ∀ a b, evalPair a b r = evalPair a b s) : r = s :=
  MvPolynomial.funext fun x => by
    have := h (fun i => x (Sum.inl i)) fun i => x (Sum.inr i)
    rw [evalPair, show Sum.elim (fun i => x (Sum.inl i)) (fun i => x (Sum.inr i)) = x from
      Sum.elim_comp_inl_inr x] at this
    simpa only [aeval_eq_eval] using this

/-- Two polynomials with the same values at all points agree. -/
theorem ext_evalSplit [Infinite K] {P S : Polynomial (SplitRing K k)}
    (h : ∀ a b t, evalSplit a b t P = evalSplit a b t S) : P = S := by
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun n => ?_)
  refine ext_evalPair fun a b => ?_
  have h1 : P.map (evalPair a b : SplitRing K k →+* K) =
      S.map (evalPair a b : SplitRing K k →+* K) :=
    Polynomial.funext fun t => by rw [← evalSplit_apply, ← evalSplit_apply, h]
  have h2 := congrArg (fun g => g.coeff n) h1
  simp only [Polynomial.coeff_map] at h2
  exact h2

theorem evalSplit_evalAt (a b : NonzeroIndex k → K) (t : K) {m : ℕ}
    (z : BitVec m → Polynomial (SplitRing K k)) (f : MvPolynomial (NonzeroIndex m) ℤ) :
    evalSplit a b t (evalAt z f) = evalAt (fun i => evalSplit a b t (z i)) f := by
  have h := hom_eval₂ f (Int.castRingHom (Polynomial (SplitRing K k)))
    (evalSplit a b t : Polynomial (SplitRing K k) →+* K) fun i => z i.1
  rw [RingHom.ext_int ((evalSplit a b t : Polynomial (SplitRing K k) →+* K).comp
    (Int.castRingHom _)) (Int.castRingHom K)] at h
  exact h

theorem evalSplit_splitGeneric (ι : K) (a b : NonzeroIndex k → K) (t : K) (m : BitVec (k + 1)) :
    evalSplit a b t (splitGeneric ι m) = splitVector ι a b t m := by
  rw [splitGeneric, map_splitVector]
  congr 1
  · funext i
    simp
  · funext i
    simp
  · simp

theorem splitNorm_monic : (splitNorm K k).Monic :=
  Polynomial.monic_X_pow_add_C _ two_ne_zero

theorem evalSplit_splitCofactor (ι : K) (hk : 2 ≤ k + 1) (a b : NonzeroIndex k → K) (t : K) :
    evalSplit a b t (splitCofactor ι hk) = splitValue ι hk a b t := by
  rw [splitCofactor, evalSplit_evalAt, splitValue]
  congr 1
  exact funext fun m => evalSplit_splitGeneric ι a b t m

/-- The reflection `t ↦ -t`. -/
noncomputable def negEquiv (K : Type u) [Field K] (k : ℕ) :
    Polynomial (SplitRing K k) ≃+* Polynomial (SplitRing K k) :=
  (Polynomial.algEquivAevalNegX : Polynomial (SplitRing K k) ≃ₐ[SplitRing K k] _).toRingEquiv

/-- The exchange of `a` and `b`. -/
noncomputable def swapPair (K : Type u) [Field K] (k : ℕ) : SplitRing K k ≃+* SplitRing K k :=
  (renameEquiv K (Equiv.sumComm (NonzeroIndex k) (NonzeroIndex k))).toRingEquiv

/-- The exchange of `a` with `b` and of `t` with `-t`. -/
noncomputable def swapEquiv (K : Type u) [Field K] (k : ℕ) :
    Polynomial (SplitRing K k) ≃+* Polynomial (SplitRing K k) :=
  (Polynomial.mapEquiv (swapPair K k)).trans (negEquiv K k)

theorem negEquiv_apply (P : Polynomial (SplitRing K k)) :
    negEquiv K k P = P.comp (-Polynomial.X) := by
  change Polynomial.aeval (-Polynomial.X) P = _
  rw [Polynomial.comp, Polynomial.aeval_def]
  rfl

theorem evalSplit_negEquiv (a b : NonzeroIndex k → K) (t : K) (P : Polynomial (SplitRing K k)) :
    evalSplit a b t (negEquiv K k P) = evalSplit a b (-t) P := by
  rw [negEquiv_apply, evalSplit_apply, evalSplit_apply, Polynomial.map_comp, Polynomial.eval_comp]
  simp

theorem evalPair_swapPair (a b : NonzeroIndex k → K) (r : SplitRing K k) :
    evalPair a b (swapPair K k r) = evalPair b a r := by
  change aeval (Sum.elim a b) (rename Sum.swap r) = aeval (Sum.elim b a) r
  rw [aeval_rename]
  congr 2
  funext i
  rcases i with i | i <;> rfl

theorem swapEquiv_apply (P : Polynomial (SplitRing K k)) :
    swapEquiv K k P = negEquiv K k (P.map (swapPair K k : SplitRing K k →+* SplitRing K k)) := rfl

theorem evalSplit_swapEquiv (a b : NonzeroIndex k → K) (t : K) (P : Polynomial (SplitRing K k)) :
    evalSplit a b t (swapEquiv K k P) = evalSplit b a (-t) P := by
  rw [swapEquiv_apply, evalSplit_negEquiv, evalSplit_apply, evalSplit_apply, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun r => evalPair_swapPair a b r

theorem coeff_zero_negEquiv (P : Polynomial (SplitRing K k)) :
    (negEquiv K k P).coeff 0 = P.coeff 0 := by
  rw [negEquiv_apply, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp [Polynomial.coeff_zero_eq_eval_zero]

theorem coeff_zero_swapEquiv (P : Polynomial (SplitRing K k)) :
    (swapEquiv K k P).coeff 0 = swapPair K k (P.coeff 0) := by
  rw [swapEquiv_apply, coeff_zero_negEquiv, Polynomial.coeff_map]
  rfl

theorem swapPair_swapPair (r : SplitRing K k) : swapPair K k (swapPair K k r) = r := by
  change rename Sum.swap (rename Sum.swap r) = r
  rw [rename_rename, Sum.swap_swap_eq, rename_id_apply]

/-- The cofactor polynomial of level `k` in the coordinates `a`. -/
noncomputable def leftPoly (f : MvPolynomial (NonzeroIndex k) K) : SplitRing K k :=
  rename Sum.inl f

/-- The cofactor polynomial of level `k` in the coordinates `b`. -/
noncomputable def rightPoly (f : MvPolynomial (NonzeroIndex k) K) : SplitRing K k :=
  rename Sum.inr f

theorem swapPair_leftPoly (f : MvPolynomial (NonzeroIndex k) K) :
    swapPair K k (leftPoly f) = rightPoly f := by
  change rename Sum.swap (rename Sum.inl f) = _
  rw [rename_rename]
  rfl

theorem swapPair_rightPoly (f : MvPolynomial (NonzeroIndex k) K) :
    swapPair K k (rightPoly f) = leftPoly f := by
  change rename Sum.swap (rename Sum.inr f) = _
  rw [rename_rename]
  rfl

theorem swapPair_splitDot : swapPair K k (splitDot K k) = splitDot K k := by
  change rename Sum.swap (splitDot K k) = _
  simp [splitDot, mul_comm]

theorem evalPair_leftPoly (a b : NonzeroIndex k → K) (f : MvPolynomial (NonzeroIndex k) K) :
    evalPair a b (leftPoly f) = aeval a f := by
  rw [evalPair, leftPoly, aeval_rename]
  rfl

theorem evalPair_rightPoly (a b : NonzeroIndex k → K) (f : MvPolynomial (NonzeroIndex k) K) :
    evalPair a b (rightPoly f) = aeval b f := by
  rw [evalPair, rightPoly, aeval_rename]
  rfl

/-- The cofactor polynomial of level `n = k + 1` over a field. -/
noncomputable def cofactorOver (K : Type u) [Field K] (k : ℕ) (hk : 2 ≤ k) :
    MvPolynomial (NonzeroIndex k) K :=
  MvPolynomial.map (Int.castRingHom K) (cofactorPolynomial k hk)

theorem aeval_cofactorOver (hk : 2 ≤ k) (a : NonzeroIndex k → K) :
    aeval a (cofactorOver K k hk) = aeval a (cofactorPolynomial k hk) := by
  rw [cofactorOver, aeval_def, eval₂_map, aeval_def]
  congr 1

theorem evalSplit_zero_eq (a b : NonzeroIndex k → K) (P : Polynomial (SplitRing K k)) :
    evalSplit a b 0 P = evalPair a b (P.coeff 0) := by
  rw [evalSplit_apply, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  rfl

end Polynomial

section Facts

variable {K : Type u} [Field K] [CharZero K] {k : ℕ}

omit [CharZero K] in
theorem splitNorm_ne_zero : splitNorm K k ≠ 0 := splitNorm_monic.ne_zero

theorem splitDot_ne_zero (hk : 1 ≤ k) : splitDot K k ≠ 0 := by
  have h1 : (1#k) ≠ 0#k := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact one_ne_zero this
  intro h
  have h2 := evalPair_splitDot (Pi.single (⟨1#k, h1⟩ : NonzeroIndex k) (1 : K))
    (Pi.single ⟨1#k, h1⟩ 1)
  rw [h, _root_.map_zero] at h2
  simp [Pi.single_apply] at h2

theorem eq_or_eq_neg_of_mul_sq {A : Type*} [CommRing A] [IsDomain A] {n f g : A} (hn : n ≠ 0)
    (h : (n * f) ^ 2 = (n * g) ^ 2) : f = g ∨ f = -g := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact Or.inl (mul_left_cancel₀ hn h)
  · exact Or.inr (mul_left_cancel₀ hn (by rw [h, mul_neg]))

/-- The cofactor polynomial is even or odd in the newest coordinate. -/
theorem splitCofactor_neg {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k + 1) :
    negEquiv K k (splitCofactor ι hk) = splitCofactor ι hk ∨
      negEquiv K k (splitCofactor ι hk) = -splitCofactor ι hk := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  refine eq_or_eq_neg_of_mul_sq splitNorm_ne_zero (ext_evalSplit fun a b t => ?_)
  rw [_root_.map_pow, _root_.map_mul, evalSplit_splitNorm, evalSplit_negEquiv,
    evalSplit_splitCofactor, _root_.map_pow, _root_.map_mul, evalSplit_splitNorm,
    evalSplit_splitCofactor, ← det_splitElement two_ne_zero hι hk a b t, ← neg_sq t,
    ← det_splitElement two_ne_zero hι hk a b (-t), det_splitElement_neg]

/-- Exchanging `a` with `b` and `t` with `-t` changes the cofactor polynomial by a sign. -/
theorem splitCofactor_swap {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k + 1) :
    swapEquiv K k (splitCofactor ι hk) = splitCofactor ι hk ∨
      swapEquiv K k (splitCofactor ι hk) = -splitCofactor ι hk := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  refine eq_or_eq_neg_of_mul_sq splitNorm_ne_zero (ext_evalSplit fun a b t => ?_)
  rw [_root_.map_pow, _root_.map_mul, evalSplit_splitNorm, evalSplit_swapEquiv,
    evalSplit_splitCofactor, _root_.map_pow, _root_.map_mul, evalSplit_splitNorm,
    evalSplit_splitCofactor, ← det_splitElement two_ne_zero hι hk a b t, ← neg_sq t,
    show ∑ i, a i * b i = ∑ i, b i * a i from Finset.sum_congr rfl fun i _ => mul_comm _ _,
    ← det_splitElement two_ne_zero hι hk b a (-t), det_splitElement_swap]

/-- At `t = 0` the cofactor polynomial is `± (a · b) f(a) f(b)`. -/
theorem splitCofactor_coeff_zero {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k) :
    (splitCofactor ι (show 2 ≤ k + 1 by omega)).coeff 0 =
        splitDot K k * (leftPoly (cofactorOver K k hk) * rightPoly (cofactorOver K k hk)) ∨
      (splitCofactor ι (show 2 ≤ k + 1 by omega)).coeff 0 =
        -(splitDot K k * (leftPoly (cofactorOver K k hk) * rightPoly (cofactorOver K k hk))) := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  refine eq_or_eq_neg_of_mul_sq (splitDot_ne_zero (by omega)) (ext_evalPair fun a b => ?_)
  have h := splitValue_zero_sq two_ne_zero hι hk a b
  rw [_root_.map_pow, _root_.map_mul, evalPair_splitDot, ← evalSplit_zero_eq,
    evalSplit_splitCofactor, h]
  simp only [_root_.map_pow, _root_.map_mul, evalPair_splitDot, evalPair_leftPoly,
    evalPair_rightPoly, aeval_cofactorOver]
  ring

/-- The coordinate vector of the newest unit. -/
def newestVector (T : Type*) [CommRing T] (k : ℕ) (m : BitVec (k + 1)) : T :=
  if m.setWidth k = 0#k then if m.msb then 1 else 0 else 0

theorem newestVector_cons_zero (T : Type*) [CommRing T] (k : ℕ) (s : Bool) :
    newestVector T k (BitVec.cons s 0#k) = if s then 1 else 0 := by
  simp [newestVector]

theorem newestVector_cons (T : Type*) [CommRing T] {k : ℕ} (s : Bool) {i : BitVec k}
    (hi : i ≠ 0#k) : newestVector T k (BitVec.cons s i) = 0 := by
  simp [newestVector, hi]

theorem borderedBV_add_X_mul {T : Type*} [CommRing T] {m : ℕ} (w v : BitVec m → T)
    (i j : BitVec m) :
    borderedBV (fun n => Polynomial.C (w n) + Polynomial.X * Polynomial.C (v n))
      (fun n => Polynomial.C (w n) + Polynomial.X * Polynomial.C (v n)) i j =
      Polynomial.X * Polynomial.C (borderedBV v v i j) + Polynomial.C (borderedBV w w i j) := by
  unfold borderedBV
  split_ifs <;> simp <;> ring

omit [CharZero K] in
theorem isUnit_det_newestVector :
    IsUnit (borderedMatrix (newestVector (SplitRing K k) k)
      (newestVector (SplitRing K k) k)).det := by
  let _ : StarRing K := starRingOfComm
  have _ : TrivialStar K := ⟨fun _ => rfl⟩
  have h1 : ofVector (newestVector K k) = newest K k := by
    have h := splitElement_eq_add (K := K) (k := k) 0 0 0 1
    have h0 : ∀ t : K, splitElement (K := K) (k := k) 0 0 0 t =
        t • ofVector (newestVector K k) := by
      intro t
      refine (basis K (k + 1)).ext_elem fun m => ?_
      rw [splitElement, repr_ofVector, _root_.map_smul, _root_.smul_apply, repr_ofVector]
      obtain ⟨s, i, rfl⟩ := exists_cons m
      by_cases hi : i = 0#k
      · subst hi
        rw [splitVector_cons_zero, newestVector_cons_zero]
        cases s <;> simp
      · rw [show splitVector (0 : K) 0 0 t (BitVec.cons s i) = 0 from
          (splitVector_cons (0 : K) 0 0 t s ⟨i, hi⟩).trans (by simp), newestVector_cons K s hi,
          smul_zero]
    rw [h0 1, h0 0, one_smul, zero_smul, zero_add, one_smul] at h
    exact h
  have h2 : (borderedMatrix (newestVector K k) (newestVector K k)).det ≠ 0 := by
    have hz : newestVector K k 0#(k + 1) = 0 := by simp [newestVector]
    rw [borderedMatrix_self _ hz, LinearMap.det_toMatrix, h1]
    exact det_mulLeft_newest_ne_zero
  have h3 : borderedMatrix (newestVector (SplitRing K k) k) (newestVector (SplitRing K k) k) =
      (MvPolynomial.C : K →+* SplitRing K k).mapMatrix
        (borderedMatrix (newestVector K k) (newestVector K k)) := by
    ext1 i j
    refine Eq.trans ?_ (map_borderedBV (MvPolynomial.C : K →+* SplitRing K k) _ _ i j).symm
    have h : (MvPolynomial.C : K →+* SplitRing K k) ∘ newestVector K k =
        newestVector (SplitRing K k) k := by
      funext m
      simp only [Function.comp_apply, newestVector]
      split_ifs <;> simp
    rw [h]
    rfl
  rw [h3, ← RingHom.map_det]
  exact (isUnit_iff_ne_zero.2 h2).map _

/-- The leading coefficient of the cofactor polynomial in the newest coordinate is a unit. -/
theorem isUnit_leadingCoeff_splitCofactor (ι : K) (hk : 2 ≤ k + 1) :
    IsUnit (splitCofactor ι hk : Polynomial (SplitRing K k)).leadingCoeff := by
  let w : BitVec (k + 1) → SplitRing K k :=
    splitVector ι (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) 0
  have h1 : (splitGeneric ι : BitVec (k + 1) → Polynomial (SplitRing K k)) =
      fun m => Polynomial.C (w m) +
        Polynomial.X * Polynomial.C (newestVector (SplitRing K k) k m) := by
    funext m
    refine ext_evalSplit fun a b t => ?_
    rw [evalSplit_splitGeneric, _root_.map_add, _root_.map_mul, evalSplit_C, evalSplit_X,
      evalSplit_C, map_splitVector]
    have ha : (evalPair a b : SplitRing K k → K) ∘ (fun i => X (Sum.inl i)) = a :=
      funext fun i => evalPair_inl a b i
    have hb : (evalPair a b : SplitRing K k → K) ∘ (fun i => X (Sum.inr i)) = b :=
      funext fun i => evalPair_inr a b i
    rw [ha, hb, _root_.map_zero]
    obtain ⟨s, i, rfl⟩ := exists_cons m
    by_cases hi : i = 0#k
    · subst hi
      rw [splitVector_cons_zero, splitVector_cons_zero, newestVector_cons_zero]
      cases s <;> simp
    · rw [(splitVector_cons ι a b t s ⟨i, hi⟩).trans (splitVector_cons ι a b 0 s ⟨i, hi⟩).symm,
        newestVector_cons _ s hi, _root_.map_zero, mul_zero, add_zero]
  have h2 : borderedMatrix (splitGeneric ι : BitVec (k + 1) → Polynomial (SplitRing K k))
      (splitGeneric ι) = (Polynomial.X : Polynomial (SplitRing K k)) •
        (borderedMatrix (newestVector (SplitRing K k) k) (newestVector (SplitRing K k) k)).map
          Polynomial.C + (borderedMatrix w w).map Polynomial.C := by
    ext1 i j
    rw [h1]
    exact borderedBV_add_X_mul w _ i j
  have h3 := det_borderedMatrix (splitGeneric ι : BitVec (k + 1) → Polynomial (SplitRing K k))
    (splitGeneric ι)
  rw [borderedPfaffian_eq hk (splitGeneric ι) _ (splitVector_zero ι _ _ _), h2] at h3
  have h4 := Polynomial.natDegree_det_X_add_C_le
    (borderedMatrix (newestVector (SplitRing K k) k) (newestVector (SplitRing K k) k))
    (borderedMatrix w w)
  have h5 := Polynomial.coeff_det_X_add_C_card
    (borderedMatrix (newestVector (SplitRing K k) k) (newestVector (SplitRing K k) k))
    (borderedMatrix w w)
  have hu := isUnit_det_newestVector (K := K) (k := k)
  rw [h3] at h4 h5
  have h6 : (((-(∑ e, splitGeneric ι e * splitGeneric ι e) * evalAt (splitGeneric ι)
      (cofactorPolynomial (k + 1) hk)) ^ 2 : Polynomial (SplitRing K k))).leadingCoeff =
      (borderedMatrix (newestVector (SplitRing K k) k) (newestVector (SplitRing K k) k)).det := by
    rw [← h5, Polynomial.leadingCoeff]
    congr 1
    exact le_antisymm h4 (Polynomial.le_natDegree_of_ne_zero (by rw [h5]; exact hu.ne_zero))
  rw [← h6, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul] at hu
  exact isUnit_of_mul_isUnit_right ((isUnit_pow_iff two_ne_zero).1 hu)

/-- Every divisor of the cofactor polynomial has a constant leading coefficient. -/
theorem exists_leadingCoeff_of_dvd {ι : K} (hk : 2 ≤ k + 1)
    {P : Polynomial (SplitRing K k)} (hP : P ∣ splitCofactor ι hk) :
    ∃ l : K, l ≠ 0 ∧ P.leadingCoeff = MvPolynomial.C l := by
  obtain ⟨S, hS⟩ := hP
  have h := isUnit_leadingCoeff_splitCofactor ι hk
  rw [hS, Polynomial.leadingCoeff_mul] at h
  obtain ⟨l, hl, h1⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (isUnit_of_mul_isUnit_left h)
  exact ⟨l, hl.ne_zero, h1⟩

omit [CharZero K] in
/-- The constant coefficient of a divisor of the cofactor polynomial at a point is, up to the
leading coefficient, a product of roots. -/
theorem exists_roots_of_dvd [IsAlgClosed K] {ι : K} (hk : 2 ≤ k + 1)
    {P : Polynomial (SplitRing K k)} (hP : P ∣ splitCofactor ι hk) {l : K} (hl : l ≠ 0)
    (hPl : P.leadingCoeff = MvPolynomial.C l) (a b : NonzeroIndex k → K) :
    ∃ m : Multiset K, m.card = P.natDegree ∧
      (∀ x ∈ m, evalSplit a b x P = 0 ∧ splitValue ι hk a b x = 0) ∧
      evalPair a b (P.coeff 0) = l * (m.map fun x => -x).prod := by
  set φ : SplitRing K k →+* K := (evalPair a b : SplitRing K k →+* K) with hφ
  have h1 : φ P.leadingCoeff = l := by
    rw [hPl]
    simp [hφ, evalPair]
  have h2 : (P.map φ).natDegree = P.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ (by rw [h1]; exact hl)
  have h3 : (P.map φ).leadingCoeff = l := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ (by rw [h1]; exact hl), h1]
  have hs := IsAlgClosed.splits (P.map φ)
  refine ⟨(P.map φ).roots, by rw [← h2, hs.natDegree_eq_card_roots], fun x hx => ?_, ?_⟩
  · have h4 : evalSplit a b x P = 0 := by
      rw [evalSplit_apply]
      exact Polynomial.isRoot_of_mem_roots hx
    refine ⟨h4, ?_⟩
    rw [← evalSplit_splitCofactor]
    obtain ⟨S, hS⟩ := hP
    rw [hS, _root_.map_mul, h4, zero_mul]
  · have h5 : evalPair a b (P.coeff 0) = (P.map φ).eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rfl
    rw [h5]
    conv_lhs => rw [hs.eq_prod_roots]
    rw [h3, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    congr 3
    funext x
    simp

end Facts

end Tower

end CayleyDickson
