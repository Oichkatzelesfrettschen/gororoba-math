/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.TwoTermNullity
public import GororobaMath.CayleyDickson.TwoTermRecursion

/-!
# The nullity of a two-term operand with a square root of `-1`

Over a nontrivial commutative ring `R` with the identity as star, in which `2` is a
non-zero-divisor and `I * I = -1`, the kernels of left multiplication by `e i + e j` and by
`e i + I • e j` on `Tower R k`, `i ≠ j`, are free modules whose ranks add to `2 ^ (k - 1)`, half the
dimension `2 ^ k` of the tower. Over a field the rank is the dimension of the kernel.

Convention: the product is `(p, q) (c, d) = (p c - star d q, d p + q star c)` of
`GororobaMath.CayleyDickson.Tower`, the basis is `Tower.basis` (the elements `e p`, indexed by
`BitVec k` with the top bit outermost), and the signs are `Tower.negSign`, the convention of
`gororoba_quantum/cd_core.py` (`cd_sign`).

The coordinate of `(e i + I • e j) * y` at `i ^^^ x` involves the coordinates of `y` at `x` and at
its partner `x' = partner i j x` alone, and gives `y x = ± I * y x'` with the sign of
`Tower.pairSign`. Scaling the coordinate at the larger index of each pair by `I` turns these
relations into those of `pairedSubmodule` with the sign reversed at the larger index
(`twistSign`). A pair whose two relations agree for `e i + e j` therefore disagrees for
`e i + I • e j` and conversely, so each of the `2 ^ (k - 1)` pairs gives one free coordinate to
exactly one of the two kernels. The proof of the sum and of the second rank reads the values of the
sign table and none of its laws; the operand `1 + I • e j` also uses that the index `0` has no
aligned pair (`Tower.alignedPairCount_zero_left`).

## Main results

* `CayleyDickson.card_isPairRep_add_twistSign`: the representatives of the agreeing pairs of `δ`
  and of `twistSign σ δ key` together count every pair once.
* `Tower.mem_ker_mulLeft_e_add_smul_e`: the kernel of `e i + I • e j` in scaled coordinates.
* `Tower.free_ker_mulLeft_e_add_smul_e`: for `i ≠ j` that kernel is a free module.
* `Tower.two_mul_finrank_ker_add_finrank_ker_smul`: for `i ≠ j` twice the sum of the two ranks is
  `2 ^ k`.
* `Tower.finrank_ker_mulLeft_e_add_smul_e`: for `i ≠ j` the rank for `e i + I • e j` is
  `2 ^ (k - 1)` minus the rank for `e i + e j`.
* `Tower.finrank_ker_mulLeft_one_add_smul_e`: the operand `1 + I • e j`, `j ≠ 0`, whose real part
  is `1`, has a kernel of rank `2 ^ (k - 1)`.
-/

@[expose] public section

namespace CayleyDickson

open Module

section Twist

variable {ι : Type*} (σ : ι → ι) (δ : ι → Bool) (key : ι → ℕ)

/-- The sign `δ`, reversed at the element of larger key of each pair `{x, σ x}` of two elements, and
at every fixed point of `σ`. -/
def twistSign (x : ι) : Bool := if key x < key (σ x) then δ x else !δ x

variable {σ δ key}

/-- A representative of an agreeing pair of `twistSign` is a representative of a pair on which
`δ` disagrees. -/
theorem isPairRep_twistSign_iff (hσ : ∀ x, σ (σ x) = x) {x : ι} :
    IsPairRep (twistSign σ δ key) key (σ := σ) x ↔ key x < key (σ x) ∧ δ x ≠ δ (σ x) := by
  unfold IsPairRep twistSign
  rw [hσ]
  refine and_congr_right fun h => ?_
  rw [ite_eq_left h, ite_eq_right (by omega)]
  cases δ x <;> cases δ (σ x) <;> decide

/-- Every pair of a fixed-point-free involution agrees for exactly one of `δ` and
`twistSign σ δ key`. -/
theorem card_isPairRep_add_twistSign [Fintype ι] (hσ : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x ≠ x) (hkey : Function.Injective key) :
    2 * ((Finset.univ.filter (IsPairRep δ key (σ := σ))).card +
      (Finset.univ.filter (IsPairRep (twistSign σ δ key) key (σ := σ))).card) =
        Fintype.card ι := by
  have hall := card_agree_eq_two_mul (δ := fun _ => true) hσ hfix hkey
  have hsplit : (Finset.univ.filter (IsPairRep (fun _ => true) key (σ := σ))).card =
      (Finset.univ.filter (IsPairRep δ key (σ := σ))).card +
        (Finset.univ.filter (IsPairRep (twistSign σ δ key) key (σ := σ))).card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun x => δ x = δ (σ x)),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    · ext x
      simp [IsPairRep]
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPairRep_twistSign_iff hσ]
      simp [IsPairRep]
  rw [← hsplit, ← hall, Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ]

end Twist

namespace Tower

universe u

variable {R : Type u} [CommRing R]

/-- The scaling of the coordinate functions by `I`, `I * I = -1`, at the larger index of each pair
`{x, partner i j x}` of two elements; for `i = j`, where every index is its own partner, it scales
every coordinate. -/
noncomputable def twistScale {I : R} (hI : I * I = -1) {k : ℕ} (i j : BitVec k) :
    (BitVec k → R) ≃ₗ[R] (BitVec k → R) :=
  LinearEquiv.piCongrRight fun x =>
    LinearEquiv.smulOfUnit
      (if x.toNat < (partner i j x).toNat then 1
        else (⟨I, -I, by rw [mul_neg, hI, neg_neg], by rw [neg_mul, hI, neg_neg]⟩ : Rˣ))

theorem twistScale_apply {I : R} (hI : I * I = -1) {k : ℕ} (i j x : BitVec k)
    (y : BitVec k → R) :
    twistScale hI i j y x = if x.toNat < (partner i j x).toNat then y x else I * y x := by
  unfold twistScale
  rw [LinearEquiv.piCongrRight_apply]
  split_ifs with h
  · exact one_smul R (y x)
  · rfl

variable [StarRing R] [TrivialStar R]

/-- The coordinate of `(e i + I • e j) * y` at `i ^^^ x` in terms of the coordinates of `y` at `x`
and at its partner. -/
theorem repr_e_add_smul_e_mul (I : R) {k : ℕ} (i j x : BitVec k) (y : Tower R k) :
    (basis R k).repr ((e R k i + I • e R k j) * y) (i ^^^ x) =
      (if negSign k i x then -(basis R k).repr y x else (basis R k).repr y x) +
        I * (if negSign k j (partner i j x) then -(basis R k).repr y (partner i j x)
          else (basis R k).repr y (partner i j x)) := by
  rw [add_mul, map_add, Finsupp.add_apply, smul_mul_assoc', map_smul, Finsupp.smul_apply,
    smul_eq_mul, repr_e_mul, repr_e_mul, xor_xor_cancel_left, xor_xor_eq_partner]

/-- The kernel of left multiplication by `e i + I • e j`, `i ≠ j`, in scaled coordinates. -/
theorem mem_ker_mulLeft_e_add_smul_e {I : R} (hI : I * I = -1) {k : ℕ} {i j : BitVec k}
    (hij : i ≠ j) (y : Tower R k) :
    y ∈ LinearMap.ker (mulLeft R k (e R k i + I • e R k j)) ↔
      ((basis R k).equivFun.trans (twistScale hI i j)) y ∈
        pairedSubmodule (partner i j) (twistSign (partner i j) (pairSign i j) BitVec.toNat) := by
  rw [mem_ker_iff_repr_xor i, mem_pairedSubmodule]
  refine forall_congr' fun x => ?_
  have hne : x.toNat ≠ (partner i j x).toNat := fun h =>
    hij ((partner_eq_self_iff i j x).1 (BitVec.eq_of_toNat_eq h).symm)
  rw [mulLeft_apply, repr_e_add_smul_e_mul, LinearEquiv.trans_apply, twistScale_apply,
    twistScale_apply, partner_partner, twistSign, pairSign]
  simp only [Basis.equivFun_apply]
  generalize (basis R k).repr y x = a
  generalize (basis R k).repr y (partner i j x) = b
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [ite_eq_left h, ite_eq_right h.not_gt]
    cases negSign k i x <;> cases negSign k j (partner i j x) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true] <;>
      constructor <;> intro h' <;> first | linear_combination h' | linear_combination -h'
  · simp only [ite_eq_left h, ite_eq_right h.not_gt]
    cases negSign k i x <;> cases negSign k j (partner i j x) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true] <;>
      constructor <;> intro h' <;> first
        | linear_combination I * h' - b * hI
        | linear_combination I * h' + b * hI
        | linear_combination -I * h' - b * hI
        | linear_combination -I * h' + b * hI
        | linear_combination I * h' - a * hI
        | linear_combination I * h' + a * hI
        | linear_combination -I * h' - a * hI
        | linear_combination -I * h' + a * hI

/-- For `i ≠ j` the scaled coordinate map carries the kernel of left multiplication by
`e i + I • e j` onto the paired submodule that describes it. -/
noncomputable def kerEquivTwisted {I : R} (hI : I * I = -1) {k : ℕ} {i j : BitVec k}
    (hij : i ≠ j) :
    LinearMap.ker (mulLeft R k (e R k i + I • e R k j)) ≃ₗ[R]
      pairedSubmodule (R := R) (partner i j)
        (twistSign (partner i j) (pairSign i j) BitVec.toNat) :=
  (((basis R k).equivFun.trans (twistScale hI i j)).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (by
      ext z
      rw [Submodule.mem_map_equiv, mem_ker_mulLeft_e_add_smul_e hI hij,
        LinearEquiv.apply_symm_apply]))

/-- For `i ≠ j` the kernel of left multiplication by `e i + I • e j` is a free module. -/
theorem free_ker_mulLeft_e_add_smul_e (h2 : IsLeftRegular (2 : R)) {I : R} (hI : I * I = -1)
    {k : ℕ} {i j : BitVec k} (hij : i ≠ j) :
    Module.Free R (LinearMap.ker (mulLeft R k (e R k i + I • e R k j))) :=
  Module.Free.of_equiv ((kerEquivTwisted hI hij).trans
    (pairedEquiv (partner_partner i j)
      (fun x hx => absurd ((partner_eq_self_iff i j x).1 hx) hij)
      (fun _ _ h => BitVec.eq_of_toNat_eq h) (add_self_eq_zero_of_isLeftRegular h2))).symm

/-- The complex two-term law: for `i ≠ j` the ranks of the kernels of left multiplication by
`e i + e j` and by `e i + I • e j`, `I * I = -1`, add to half of `2 ^ k`, the dimension of level
`k`. -/
theorem two_mul_finrank_ker_add_finrank_ker_smul [Nontrivial R] (h2 : IsLeftRegular (2 : R))
    {I : R} (hI : I * I = -1) {k : ℕ} {i j : BitVec k} (hij : i ≠ j) :
    2 * (finrank R (LinearMap.ker (mulLeft R k (e R k i + e R k j))) +
      finrank R (LinearMap.ker (mulLeft R k (e R k i + I • e R k j)))) = 2 ^ k := by
  have hσ : ∀ x, partner i j (partner i j x) = x := partner_partner i j
  have hne : ∀ x, partner i j x ≠ x := fun x h => hij ((partner_eq_self_iff i j x).1 h)
  have hkey : Function.Injective (BitVec.toNat (w := k)) := fun _ _ h => BitVec.eq_of_toNat_eq h
  rw [(kerEquivTwisted hI hij).finrank_eq,
    finrank_ker_eq_paired _ _ _ (mem_ker_mulLeft_e_add_e i j),
    finrank_pairedSubmodule (key := BitVec.toNat) hσ (fun x hx => absurd hx (hne x)) hkey
      (add_self_eq_zero_of_isLeftRegular h2),
    finrank_pairedSubmodule (key := BitVec.toNat) hσ (fun x hx => absurd hx (hne x)) hkey
      (add_self_eq_zero_of_isLeftRegular h2),
    card_isPairRep_add_twistSign hσ hne hkey, Fintype.card_congr BitVec.equivFin.toEquiv,
    Fintype.card_fin]

/-- For `i ≠ j` the rank of the kernel of left multiplication by `e i + I • e j` is half the
dimension minus that for `e i + e j`. The index `0` is allowed: `e 0 = 1`. -/
theorem finrank_ker_mulLeft_e_add_smul_e [Nontrivial R] (h2 : IsLeftRegular (2 : R))
    {I : R} (hI : I * I = -1) {k : ℕ} {i j : BitVec k} (hij : i ≠ j) :
    finrank R (LinearMap.ker (mulLeft R k (e R k i + I • e R k j))) =
      2 ^ (k - 1) - finrank R (LinearMap.ker (mulLeft R k (e R k i + e R k j))) := by
  have h := two_mul_finrank_ker_add_finrank_ker_smul h2 hI hij
  cases k with
  | zero => exact absurd (Subsingleton.elim i j) hij
  | succ k =>
    rw [pow_succ] at h
    rw [Nat.add_sub_cancel]
    omega

/-- The operand `1 + I • e j`, `j ≠ 0`, has a kernel of rank half the dimension, although its real
part is `1`: with a square root of `-1` in the ring a zero divisor need not be pure. -/
theorem finrank_ker_mulLeft_one_add_smul_e [Nontrivial R] (h2 : IsLeftRegular (2 : R))
    {I : R} (hI : I * I = -1) {k : ℕ} {j : BitVec k} (hj : j ≠ 0#k) :
    finrank R (LinearMap.ker (mulLeft R k (1 + I • e R k j))) = 2 ^ (k - 1) := by
  rw [← e_zero, finrank_ker_mulLeft_e_add_smul_e h2 hI hj.symm, finrank_ker_mulLeft_e_add_e h2,
    alignedPairCount_zero_left, Nat.sub_zero]

end Tower

end CayleyDickson
