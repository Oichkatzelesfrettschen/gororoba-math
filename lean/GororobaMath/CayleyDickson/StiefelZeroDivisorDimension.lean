/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.PolynomialZeroSetDimension
public import GororobaMath.CayleyDickson.AnnihilatorBound
public import GororobaMath.CayleyDickson.DoublyPureDeterminant
public import GororobaMath.CayleyDickson.StiefelSupport

/-!
# The dimension of the set of Stiefel zero divisors

A Stiefel element is `mk p q` with pure halves of equal norm and zero dot product. The complex
coordinates `z = p + i q` identify the pairs of pure elements with `ℂ ^ (2 ^ k - 1)`
(`Tower.exists_complexCoordinate_eq`, `Tower.complexCoordinate_inj`), the Stiefel elements with the
quadric `∑ z_b² = 0`, and from level 4 on the Stiefel zero divisors with the common zeros of that
form and the cofactor polynomial (`Tower.stiefelZeroDivisorSet_eq`). A zero divisor here is an
element `y` with `y * x = 0` for some `x ≠ 0`, and the zero element belongs to both sets. The
Hausdorff dimension refers to the maximum metric of the coordinates, which is equivalent to the
Euclidean one.

## Main results

* `Tower.four_le_finrank_ker_stiefel`: at level 5 the annihilator of a nonzero Stiefel element has
  real dimension at least 4.
* `Tower.dimH_stiefelZeroDivisorSet`: at every level `n = k + 1 ≥ 6` the Stiefel zero divisors have
  Hausdorff dimension `2 ^ n - 6` in every neighborhood of each of them, and the unit pairs among
  them `2 ^ n - 7`. The set is a cone (`Tower.smul_mem_stiefelZeroDivisorSet`) and holds unit pairs
  (`Tower.exists_mem_stiefelZeroDivisorSet_sqNorm`).
* `Tower.totalDegree_cofactorPolynomial`: the cofactor polynomial has degree `2 ^ (n - 2) - 2`.
* `Tower.dimH_stiefelSet`: at every level `n ≥ 4` the Stiefel elements have dimension `2 ^ n - 4`
  in the same sense and the unit pairs `2 ^ n - 5`, so the zero divisors have codimension 2.
-/

@[expose] public section

open Set Module Filter Topology MvPolynomial PolynomialZeroSet

namespace CayleyDickson

namespace Tower

section Nullity

/-- A nonzero real Stiefel element of level 5 has an annihilator of real dimension at least 4. -/
theorem four_le_finrank_ker_stiefel {p q : Tower ℝ 4} (hp : re 4 p = 0) (hq : re 4 q = 0)
    (hpp : dot 4 p p = dot 4 q q) (hpq : dot 4 p q = 0) (hy : mk p q ≠ 0) :
    4 ≤ finrank ℝ (LinearMap.ker (mulLeft ℝ 5 (mk p q))) := by
  obtain ⟨x, hx0, hx⟩ := stiefel_zero_divisor_real hp hq hpp hpq
  have h1 := four_dvd_finrank_ker_mulLeft_of_ne_zero (k := 4) (by norm_num) hy
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => hx0 ?_) h1
  have : Module.Finite ℝ (Tower ℝ 5) := Module.Finite.of_basis (basis ℝ 5)
  have h2 : x ∈ LinearMap.ker (mulLeft ℝ 5 (mk p q)) := hx
  rwa [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot] at h2

end Nullity

section Dimension

variable {k : ℕ}

/-- The complex coordinate vectors `p + i q` of the real Stiefel elements `mk p q` of level
`k + 1`. -/
def stiefelSet (k : ℕ) : Set (NonzeroIndex k → ℂ) :=
  {z | ∃ p q : Tower ℝ k, re k p = 0 ∧ re k q = 0 ∧ dot k p p = dot k q q ∧ dot k p q = 0 ∧
    complexCoordinate p q = z}

/-- The complex coordinate vectors `p + i q` of the real Stiefel elements `mk p q` of level
`k + 1` that are left zero divisors. -/
def stiefelZeroDivisorSet (k : ℕ) : Set (NonzeroIndex k → ℂ) :=
  {z | ∃ p q : Tower ℝ k, re k p = 0 ∧ re k q = 0 ∧ dot k p p = dot k q q ∧ dot k p q = 0 ∧
    (∃ x : Tower ℝ (k + 1), x ≠ 0 ∧ mk p q * x = 0) ∧ complexCoordinate p q = z}

/-- The pure element with given real coordinates away from the index `0`. -/
noncomputable def pureLift (g : NonzeroIndex k → ℝ) : Tower ℝ k :=
  (basis ℝ k).equivFun.symm fun b => if h : b ≠ 0#k then g ⟨b, h⟩ else 0

theorem repr_pureLift (g : NonzeroIndex k → ℝ) (b : BitVec k) :
    (basis ℝ k).repr (pureLift g) b = if h : b ≠ 0#k then g ⟨b, h⟩ else 0 :=
  congrFun ((basis ℝ k).equivFun.apply_symm_apply _) b

theorem complexCoordinate_re (p q : Tower ℝ k) (b : NonzeroIndex k) :
    (complexCoordinate p q b).re = (basis ℝ k).repr p b.1 := by simp [complexCoordinate]

theorem complexCoordinate_im (p q : Tower ℝ k) (b : NonzeroIndex k) :
    (complexCoordinate p q b).im = (basis ℝ k).repr q b.1 := by simp [complexCoordinate]

theorem re_pureLift (g : NonzeroIndex k → ℝ) : re k (pureLift g) = 0 := by
  rw [re_eq_repr_zero, repr_pureLift]
  simp

/-- Every complex vector is the coordinate vector of a pair of pure elements. -/
theorem exists_complexCoordinate_eq (z : NonzeroIndex k → ℂ) :
    ∃ p q : Tower ℝ k, re k p = 0 ∧ re k q = 0 ∧ complexCoordinate p q = z := by
  refine ⟨pureLift fun b => (z b).re, pureLift fun b => (z b).im, re_pureLift _, re_pureLift _, ?_⟩
  ext b
  refine Complex.ext ?_ ?_
  · rw [complexCoordinate_re, repr_pureLift, dite_eq_left b.2]
  · rw [complexCoordinate_im, repr_pureLift, dite_eq_left b.2]

/-- A pure element is determined by its coordinates away from the index `0`. -/
theorem eq_of_repr_eq {p p' : Tower ℝ k} (hp : re k p = 0) (hp' : re k p' = 0)
    (h : ∀ b : NonzeroIndex k, (basis ℝ k).repr p b.1 = (basis ℝ k).repr p' b.1) : p = p' := by
  refine (basis ℝ k).ext_elem fun b => ?_
  by_cases hb : b = 0#k
  · rw [hb, ← re_eq_repr_zero, ← re_eq_repr_zero, hp, hp']
  · exact h ⟨b, hb⟩

/-- The coordinate vector determines the pair of pure elements. -/
theorem complexCoordinate_inj {p q p' q' : Tower ℝ k} (hp : re k p = 0) (hq : re k q = 0)
    (hp' : re k p' = 0) (hq' : re k q' = 0)
    (h : complexCoordinate p q = complexCoordinate p' q') : p = p' ∧ q = q' :=
  ⟨eq_of_repr_eq hp hp' fun b => by
    rw [← complexCoordinate_re p q, h, complexCoordinate_re],
  eq_of_repr_eq hq hq' fun b => by
    rw [← complexCoordinate_im p q, h, complexCoordinate_im]⟩

theorem sum_complexCoordinate_sq {p q : Tower ℝ k} (hp : re k p = 0) (hq : re k q = 0) :
    ∑ b, complexCoordinate p q b ^ 2 =
      ((dot k p p - dot k q q : ℝ) : ℂ) + 2 * Complex.I * ((dot k p q : ℝ) : ℂ) := by
  rw [← aeval_normPolynomial p q hp hq, normPolynomial, _root_.map_sum]
  simp only [_root_.map_pow, aeval_X]

theorem sum_complexCoordinate_sq_eq_zero_iff {p q : Tower ℝ k} (hp : re k p = 0)
    (hq : re k q = 0) : ∑ b, complexCoordinate p q b ^ 2 = 0 ↔
      dot k p p = dot k q q ∧ dot k p q = 0 := by
  rw [sum_complexCoordinate_sq hp hq]
  constructor
  · intro h
    have h1 : dot k p p - dot k q q = 0 := by simpa using congrArg Complex.re h
    have h2 : dot k p q = 0 := by simpa using congrArg Complex.im h
    exact ⟨sub_eq_zero.1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- The squared norm of the coordinate vector is the squared norm of the element, so the pairs of
unit vectors are the Stiefel elements with `sqNorm z = 2`. -/
theorem sqNorm_complexCoordinate {p q : Tower ℝ k} (hp : re k p = 0) (hq : re k q = 0) :
    sqNorm (complexCoordinate p q) = dot k p p + dot k q q := by
  have hs : ∀ g : BitVec k → ℝ, g 0#k = 0 → ∑ b : NonzeroIndex k, g b.1 = ∑ b, g b := fun g hg => by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun b : BitVec k => b ≠ 0#k) g]
    refine (add_eq_left.2 (Finset.sum_eq_zero fun b _ => ?_)).symm
    rw [not_not.1 b.2, hg]
  rw [dot_eq_sum_repr, dot_eq_sum_repr, ← Finset.sum_add_distrib,
    ← hs _ (by rw [← re_eq_repr_zero, ← re_eq_repr_zero, hp, hq]; ring)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [complexCoordinate_re, complexCoordinate_im]
  ring

theorem stiefelSet_eq (k : ℕ) : stiefelSet k = {z | ∑ b, z b ^ 2 = 0} := by
  ext z
  constructor
  · rintro ⟨p, q, hp, hq, h1, h2, rfl⟩
    exact (sum_complexCoordinate_sq_eq_zero_iff hp hq).2 ⟨h1, h2⟩
  · intro hz
    obtain ⟨p, q, hp, hq, rfl⟩ := exists_complexCoordinate_eq z
    obtain ⟨h1, h2⟩ := (sum_complexCoordinate_sq_eq_zero_iff hp hq).1 hz
    exact ⟨p, q, hp, hq, h1, h2, rfl⟩

/-- The cofactor polynomial with complex coefficients. -/
noncomputable def complexCofactor (k : ℕ) (hk : 2 ≤ k) : MvPolynomial (NonzeroIndex k) ℂ :=
  MvPolynomial.map (Int.castRingHom ℂ) (cofactorPolynomial k hk)

theorem eval_complexCofactor (hk : 2 ≤ k) (z : NonzeroIndex k → ℂ) :
    eval z (complexCofactor k hk) = aeval z (cofactorPolynomial k hk) := by
  rw [complexCofactor, eval_map]
  rfl

theorem eval_smul_complexCofactor (hk : 2 ≤ k) (c : ℂ) (z : NonzeroIndex k → ℂ) :
    eval (c • z) (complexCofactor k hk) =
      c ^ (2 ^ (k - 1) - 2) * eval z (complexCofactor k hk) := by
  have h := (isHomogeneous_cofactorPolynomial hk).map (Int.castRingHom ℂ)
  change eval (c • z) (MvPolynomial.map _ _) = _ * eval z (MvPolynomial.map _ _)
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i ∈ d.support, d i = 2 ^ (k - 1) - 2 := by
    have h2 := h (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply] at h2
    simpa [Finsupp.sum] using h2
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem stiefelZeroDivisorSet_eq (hk : 3 ≤ k) : stiefelZeroDivisorSet k =
    {z | ∑ b, z b ^ 2 = 0 ∧ eval z (complexCofactor k (by omega)) = 0} := by
  have hk2 : 2 ≤ k := by omega
  have key : ∀ p q : Tower ℝ k, re k p = 0 → re k q = 0 →
      ((∃ x : Tower ℝ (k + 1), x ≠ 0 ∧ mk p q * x = 0) ↔
        eval (complexCoordinate p q) (complexCofactor k hk2) = 0) := fun p q hp hq => by
    rw [eval_complexCofactor]
    by_cases hy : mk p q = 0
    · obtain ⟨rfl, rfl⟩ := mk_inj.1 (hy : mk p q = mk 0 0)
      have h0 : complexCoordinate (0 : Tower ℝ k) 0 = (0 : ℂ) • 0 := by
        ext b
        simp [complexCoordinate]
      have hd : 2 ^ (k - 1) - 2 ≠ 0 := by
        have h4 : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      refine iff_of_true ⟨e ℝ (k + 1) 0#(k + 1), e_ne_zero (R := ℝ) (k + 1) _,
        by rw [hy, zero_mul]⟩ ?_
      rw [← eval_complexCofactor, h0, eval_smul_complexCofactor, zero_pow hd, zero_mul]
    · exact exists_mul_eq_zero_iff_cofactorValue hk2 hp hq hy
  ext z
  constructor
  · rintro ⟨p, q, hp, hq, h1, h2, hx, rfl⟩
    exact ⟨(sum_complexCoordinate_sq_eq_zero_iff hp hq).2 ⟨h1, h2⟩, (key p q hp hq).1 hx⟩
  · rintro ⟨hz, hzf⟩
    obtain ⟨p, q, hp, hq, rfl⟩ := exists_complexCoordinate_eq z
    obtain ⟨h1, h2⟩ := (sum_complexCoordinate_sq_eq_zero_iff hp hq).1 hz
    exact ⟨p, q, hp, hq, h1, h2, (key p q hp hq).2 hzf, rfl⟩

theorem card_nonzeroIndex (k : ℕ) : Fintype.card (NonzeroIndex k) = 2 ^ k - 1 := by
  change Fintype.card {p : BitVec k // p ≠ 0#k} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]

/-- The cofactor polynomial is nonzero: left multiplication by `mk (e a) 0` preserves the norm. -/
theorem cofactorPolynomial_ne_zero (hk : 2 ≤ k) : cofactorPolynomial k hk ≠ 0 := by
  intro h0
  obtain ⟨⟨a, ha⟩⟩ : Nonempty (NonzeroIndex k) := Fintype.card_pos_iff.1 (by
    have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [card_nonzeroIndex]
    omega)
  have hsq : ∀ x : ℝ, 0 ≤ x * x := mul_self_nonneg
  have hy : mk (e ℝ k a) 0 ≠ 0 := fun h => e_ne_zero (R := ℝ) k a (mk_inj.1 (h : _ = mk 0 0)).1
  obtain ⟨x, hx0, hx⟩ := (exists_mul_eq_zero_iff_cofactorValue hk
    (by rw [re_e, ite_eq_right ha]) (by rw [re_eq_repr_zero, _root_.map_zero]; rfl) hy).2
      (by rw [cofactorValue, h0, _root_.map_zero])
  obtain ⟨u, v, rfl⟩ : ∃ u v : Tower ℝ k, mk u v = x := ⟨x.1, x.2, rfl⟩
  rw [mk_zero_mul_mk] at hx
  obtain ⟨h1, h2⟩ := mk_inj.1 (hx : _ = mk 0 0)
  have hu : u = 0 := eq_zero_of_dot_self_eq_zero hsq (by
    rw [← dot_e_mul_self a u, h1, dot_zero_left])
  have hv : v = 0 := eq_zero_of_dot_self_eq_zero hsq (by
    rw [← dot_mul_e_self a v, h2, dot_zero_left])
  exact hx0 (by rw [hu, hv]; rfl)

theorem totalDegree_cofactorPolynomial (hk : 2 ≤ k) :
    (cofactorPolynomial k hk).totalDegree = 2 ^ (k - 1) - 2 :=
  (isHomogeneous_cofactorPolynomial hk).totalDegree (cofactorPolynomial_ne_zero hk)

/-- The Stiefel zero divisors form a complex cone. -/
theorem smul_mem_stiefelZeroDivisorSet (hk : 3 ≤ k) {z : NonzeroIndex k → ℂ}
    (hz : z ∈ stiefelZeroDivisorSet k) (c : ℂ) : c • z ∈ stiefelZeroDivisorSet k := by
  rw [stiefelZeroDivisorSet_eq hk] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, by rw [eval_smul_complexCofactor, h2, mul_zero]⟩
  have h3 : ∑ b, (c • z) b ^ 2 = c ^ 2 * ∑ b, z b ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [h3, h1, mul_zero]

/-- Two basis elements form a unit pair among the Stiefel zero divisors. -/
theorem exists_mem_stiefelZeroDivisorSet_sqNorm (hk : 3 ≤ k) :
    ∃ z ∈ stiefelZeroDivisorSet k, sqNorm z = 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have lt : ∀ m, m < 8 → m < 2 ^ (j + 1) := fun m hm => hm.trans_le (by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) hk)
  have inj : ∀ m n, m < 8 → n < 8 → m ≠ n → BitVec.ofNat (j + 1) m ≠ BitVec.ofNat (j + 1) n :=
    fun m n hm hn hmn h => hmn (by
      have h1 := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt m hm),
        Nat.mod_eq_of_lt (lt n hn)] at h1)
  set a := BitVec.ofNat (j + 1) 1
  set b := BitVec.ofNat (j + 1) 2
  have ha : a ≠ 0#(j + 1) := inj 1 0 (by norm_num) (by norm_num) (by norm_num)
  have hb : b ≠ 0#(j + 1) := inj 2 0 (by norm_num) (by norm_num) (by norm_num)
  have hab : a ≠ b := inj 1 2 (by norm_num) (by norm_num) (by norm_num)
  have hp : re (j + 1) (e ℝ (j + 1) a) = 0 := by rw [re_e, ite_eq_right ha]
  have hq : re (j + 1) (e ℝ (j + 1) b) = 0 := by rw [re_e, ite_eq_right hb]
  have h1 : dot (j + 1) (e ℝ (j + 1) a) (e ℝ (j + 1) a) =
      dot (j + 1) (e ℝ (j + 1) b) (e ℝ (j + 1) b) := by
    rw [dot_e_e, dot_e_e, ite_eq_left rfl, ite_eq_left rfl]
  have h2 : dot (j + 1) (e ℝ (j + 1) a) (e ℝ (j + 1) b) = 0 := by rw [dot_e_e, ite_eq_right hab]
  refine ⟨complexCoordinate (e ℝ (j + 1) a) (e ℝ (j + 1) b), ⟨_, _, hp, hq, h1, h2,
    stiefel_zero_divisor_of_card_le_four (by omega) hp hq h1 h2 {a, b}
      (Finset.card_le_two.trans (by norm_num)) (fun c hc => ?_)
      fun c hc => ?_, rfl⟩, ?_⟩
  · rw [repr_e, ite_eq_right fun h => hc (by simp [h])]
  · rw [repr_e, ite_eq_right fun h => hc (by simp [h])]
  · rw [sqNorm_complexCoordinate hp hq, dot_e_e, dot_e_e, ite_eq_left rfl, ite_eq_left rfl]
    norm_num

theorem exists_mem_stiefelZeroDivisorSet_ne_zero (hk : 3 ≤ k) :
    ∃ z ∈ stiefelZeroDivisorSet k, z ≠ 0 := by
  obtain ⟨z, hz, h2⟩ := exists_mem_stiefelZeroDivisorSet_sqNorm hk
  refine ⟨z, hz, fun h0 => ?_⟩
  rw [h0] at h2
  simp [sqNorm] at h2

/-- From level 6 on (`k ≥ 5`), the Stiefel zero divisors form a cone of pure real dimension
`2 ^ (k + 1) - 6`: every neighborhood of each of them holds a part of that Hausdorff dimension.
Near a pair of unit vectors, the unit pairs among them have dimension `2 ^ (k + 1) - 7`. -/
theorem dimH_stiefelZeroDivisorSet (hk : 5 ≤ k) :
    (∀ z ∈ stiefelZeroDivisorSet k, ∀ U ∈ 𝓝 z,
      dimH (stiefelZeroDivisorSet k ∩ U) = (2 ^ (k + 1) - 6 : ℕ)) ∧
    ∀ z ∈ stiefelZeroDivisorSet k ∩ {z | sqNorm z = 2}, ∀ U ∈ 𝓝 z,
      dimH ((stiefelZeroDivisorSet k ∩ {z | sqNorm z = 2}) ∩ U) = (2 ^ (k + 1) - 7 : ℕ) := by
  have h32 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hcard := card_nonzeroIndex k
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have main : PureConeDim (2 ^ (k + 1) - 8 + 1) (stiefelZeroDivisorSet k) := by
    have hne := exists_mem_stiefelZeroDivisorSet_ne_zero (k := k) (by omega)
    rw [stiefelZeroDivisorSet_eq (by omega)] at hne ⊢
    refine pureConeDim_quadric_section (by rw [hcard]; omega) ?_ (fun c hc z hz => ?_) hne
    · obtain ⟨p, q, hp, hq, hpp, hp0, hpq, h, -⟩ := exists_stiefel_invertible_real hk
      refine ⟨complexCoordinate p q,
        (sum_complexCoordinate_sq_eq_zero_iff hp hq).2 ⟨hpp, hpq⟩, fun h0 => ?_⟩
      have hy : mk p q ≠ 0 := fun h1 => hp0 (by
        rw [(mk_inj.1 (h1 : mk p q = mk 0 0)).1, dot_zero_left])
      rw [eval_complexCofactor] at h0
      obtain ⟨x, hx0, hx⟩ := (exists_mul_eq_zero_iff_cofactorValue (by omega) hp hq hy).2 h0
      exact hx0 (h x hx)
    · rw [eval_smul_complexCofactor, hz, mul_zero]
  have e1 : 2 ^ (k + 1) - 8 + 1 + 1 = 2 ^ (k + 1) - 6 := by omega
  have e2 : 2 ^ (k + 1) - 8 + 1 = 2 ^ (k + 1) - 7 := by omega
  obtain ⟨h1, h2⟩ := main
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

/-- The Stiefel elements form a cone of pure real dimension `2 ^ (k + 1) - 4`, and the unit pairs
among them have dimension `2 ^ (k + 1) - 5`. -/
theorem dimH_stiefelSet (hk : 3 ≤ k) :
    (∀ z ∈ stiefelSet k, ∀ U ∈ 𝓝 z, dimH (stiefelSet k ∩ U) = (2 ^ (k + 1) - 4 : ℕ)) ∧
    ∀ z ∈ stiefelSet k ∩ {z | sqNorm z = 2}, ∀ U ∈ 𝓝 z,
      dimH ((stiefelSet k ∩ {z | sqNorm z = 2}) ∩ U) = (2 ^ (k + 1) - 5 : ℕ) := by
  have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hcard := card_nonzeroIndex k
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  let Q : MvPolynomial (NonzeroIndex k) ℂ := ∑ b, X b ^ 2
  have hQ : ∀ z, eval z Q = ∑ b, z b ^ 2 := fun z => by
    simp only [Q, _root_.map_sum, _root_.map_pow, eval_X]
  have main : PureConeDim (2 ^ (k + 1) - 6 + 1) (stiefelSet k) := by
    have hset : stiefelSet k = {z | eval z Q = 0} := by
      rw [stiefelSet_eq]
      ext z
      change _ = _ ↔ _ = _
      rw [hQ]
    obtain ⟨z, ⟨p, q, hp, hq, h1, h2, -, rfl⟩, hz0⟩ :=
      exists_mem_stiefelZeroDivisorSet_ne_zero (k := k) hk
    have hz : complexCoordinate p q ∈ stiefelSet k := ⟨p, q, hp, hq, h1, h2, rfl⟩
    rw [hset] at hz ⊢
    refine pureConeDim_zeroSet (by rw [hcard]; omega) (fun h0 => ?_) (fun c _ z hz => ?_)
      ⟨_, hz, hz0⟩
    · obtain ⟨b⟩ : Nonempty (NonzeroIndex k) := Fintype.card_pos_iff.1 (by omega)
      have h3 := hQ (Pi.single b 1)
      rw [h0, _root_.map_zero, Finset.sum_eq_single b (fun c _ hc => by
        rw [Pi.single_eq_of_ne hc, zero_pow two_ne_zero])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same] at h3
      norm_num at h3
    · rw [hQ] at hz ⊢
      have h3 : ∑ b, (c • z) b ^ 2 = c ^ 2 * ∑ b, z b ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [h3, hz, mul_zero]
  have e1 : 2 ^ (k + 1) - 6 + 1 + 1 = 2 ^ (k + 1) - 4 := by omega
  have e2 : 2 ^ (k + 1) - 6 + 1 = 2 ^ (k + 1) - 5 := by omega
  obtain ⟨h1, h2⟩ := main
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

end Dimension

end Tower

end CayleyDickson
