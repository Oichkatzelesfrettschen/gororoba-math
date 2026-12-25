/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.PureDoublingTransport
public import GororobaMath.CayleyDickson.SedenionCriterion
public import GororobaMath.CayleyDickson.ValuatedTower
public import GororobaMath.CayleyDickson.ZeroDivisors

/-!
# Coordinate valuations of the zero divisors of the sedenions

Convention: the product of `Tower K k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `Tower.mk` builds a pair, `Tower.basis K k` is the basis of
units indexed by `BitVec k`, and `v : Valuation K Γ` is a multiplicative valuation, so the
additive valuation of the literature is `-log v` and a minimum there is a maximum here. The star of
`K` is the identity (`TrivialStar K`). An order on `K` is compatible with addition and has
nonnegative squares (`hsq`), and `v` is convex: `0 ≤ x ≤ y` gives `v x ≤ v y` (`ConvexVal`).

By `Tower.mk_isLeftZeroDivisor_iff` a pair of octonions is a zero divisor of the sedenions exactly
when both are imaginary, orthogonal, and of equal nonzero squared norm. A sum of squares in an
ordered field has no cancellation, so its valuation is the square of the largest coordinate
valuation; equal norms therefore give the halves equal largest valuation. A vanishing sum has no
strictly dominant term, so the largest `v (a i) * v (b i)` is attained twice or is zero.
Conversely, nonnegative coordinates of the prescribed valuations give an orthogonal pair once the
coordinate of a dominant term is solved for, and a square root of the ratio of the norms, a unit
of the valuation, equalizes the norms.

## Main results

* `Tower.val_dot_self`: `v (dot x x) = nrm x ^ 2` at every level.
* `Tower.nrm_halves_eq_of_isLeftZeroDivisor`: the octonion halves of a zero divisor of the
  sedenions have equal norm; `Tower.nrm_halves_eq_of_mul_eq_zero` states it for both factors of a
  vanishing product.
* `Tower.exists_isLeftZeroDivisor_val_iff`: over a linearly ordered field with square roots of
  nonnegative elements and a surjective convex valuation, the coordinate valuations of zero
  divisors of the sedenions.
* `Tower.exists_isLeftZeroDivisor_nrm_halves`: over every field with a surjective valuation, from
  level 5 on every pair of half norms, not both zero, is that of a zero divisor.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u w

open Module

section Finite

variable {K : Type u} {Γ : Type w} [LinearOrderedCommGroupWithZero Γ] {ι : Type*} [Fintype ι]

/-- A valuation of an ordered ring that is monotone on nonnegative elements. -/
def ConvexVal [Ring K] [PartialOrder K] (v : Valuation K Γ) : Prop :=
  ∀ x y : K, 0 ≤ x → x ≤ y → v x ≤ v y

section Ring

variable [Ring K] {v : Valuation K Γ}

/-- The valuation of a sum of squares is the square of the largest valuation. -/
theorem exists_val_sum_sq [PartialOrder K] [IsOrderedAddMonoid K] (hsq : ∀ x : K, 0 ≤ x * x)
    [Nonempty ι] (hv : ConvexVal v) (a : ι → K) :
    ∃ i, v (∑ j, a j * a j) = v (a i) ^ 2 ∧ ∀ j, v (a j) ≤ v (a i) := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (a j)
  refine ⟨i, le_antisymm (v.map_sum_le fun j _ => ?_) ?_, hi⟩
  · rw [_root_.map_mul, sq]
    exact mul_le_mul' (hi j) (hi j)
  · rw [sq, ← _root_.map_mul]
    exact hv _ _ (hsq _) (Finset.single_le_sum (f := fun j => a j * a j)
      (fun j _ => hsq _) (Finset.mem_univ i))

/-- Equal sums of squares have the same largest valuation. -/
theorem exists_val_le_of_sum_sq_eq [PartialOrder K] [IsOrderedAddMonoid K]
    (hsq : ∀ x : K, 0 ≤ x * x) (hv : ConvexVal v) {a b : ι → K}
    (h : ∑ j, a j * a j = ∑ j, b j * b j) (i : ι) : ∃ j, v (a i) ≤ v (b j) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨p, hp, hpm⟩ := exists_val_sum_sq hsq hv a
  obtain ⟨q, hq, -⟩ := exists_val_sum_sq hsq hv b
  rw [h, hq] at hp
  have hpq : v (b q) = v (a p) := (pow_left_inj₀ zero_le zero_le two_ne_zero).1 hp
  exact ⟨q, hpq ▸ hpm i⟩

/-- A vanishing sum has no strictly dominant term. -/
theorem exists_ne_val_le_of_sum_eq_zero {c : ι → K} (h : ∑ j, c j = 0) {i : ι}
    (hi : v (c i) ≠ 0) : ∃ j, j ≠ i ∧ v (c i) ≤ v (c j) := by
  classical
  by_contra hcon
  have hlt : ∀ j ∈ Finset.univ.erase i, v (c j) < v (c i) := fun j hj =>
    not_le.1 fun hle => hcon ⟨j, Finset.ne_of_mem_erase hj, hle⟩
  have h1 := v.map_sum_lt hi hlt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  rw [eq_neg_of_add_eq_zero_right h, Valuation.map_neg] at h1
  exact lt_irrefl _ h1

/-- Every value is that of a nonnegative element. -/
theorem exists_nonneg_val_eq [LinearOrder K] [IsOrderedAddMonoid K] (hs : Function.Surjective v)
    (γ : Γ) : ∃ x : K, 0 ≤ x ∧ v x = γ := by
  obtain ⟨x, hx⟩ := hs γ
  refine ⟨|x|, abs_nonneg x, ?_⟩
  rcases abs_choice x with h | h <;> rw [h]
  · exact hx
  · rw [Valuation.map_neg, hx]

end Ring

variable [Field K] [LinearOrder K] {v : Valuation K Γ}

variable [IsStrictOrderedRing K]

/-- Prescribed valuations whose products have no strictly dominant term are those of two
orthogonal vectors. -/
theorem exists_orthogonal_val_eq (hv : ConvexVal v) (hs : Function.Surjective v) {α β : ι → Γ}
    (h : ∀ i, α i * β i ≠ 0 → ∃ j, j ≠ i ∧ α i * β i ≤ α j * β j) :
    ∃ a b : ι → K, (∀ i, v (a i) = α i) ∧ (∀ i, v (b i) = β i) ∧ ∑ i, a i * b i = 0 := by
  classical
  choose a ha0 ha using fun i => exists_nonneg_val_eq hs (α i)
  choose b hb0 hb using fun i => exists_nonneg_val_eq hs (β i)
  have hab : ∀ i, v (a i * b i) = α i * β i := fun i => by rw [_root_.map_mul, ha, hb]
  by_cases hz : ∀ i, α i * β i = 0
  · exact ⟨a, b, ha, hb, Finset.sum_eq_zero fun i _ => (v.zero_iff).1 ((hab i).trans (hz i))⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hz
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun i => α i * β i
  have hp0 : α p * β p ≠ 0 := fun h0 => hi₀ (le_antisymm (h0 ▸ hp i₀) zero_le)
  obtain ⟨q, hqp, hq⟩ := h p hp0
  have hS : v (∑ i ∈ Finset.univ.erase p, a i * b i) = α p * β p := by
    refine le_antisymm (v.map_sum_le fun i _ => (hab i).le.trans (hp i)) ?_
    refine hq.trans ((hab q).ge.trans (hv _ _ (mul_nonneg (ha0 q) (hb0 q)) ?_))
    exact Finset.single_le_sum (f := fun i => a i * b i)
      (fun i _ => mul_nonneg (ha0 i) (hb0 i)) (Finset.mem_erase.2 ⟨hqp, Finset.mem_univ q⟩)
  have hαp : α p ≠ 0 := left_ne_zero_of_mul hp0
  have hap : a p ≠ 0 := fun h0 => hαp (by rw [← ha p, h0, _root_.map_zero])
  refine ⟨a, Function.update b p (-(∑ i ∈ Finset.univ.erase p, a i * b i) / a p), ha,
    fun i => ?_, ?_⟩
  · by_cases hi : i = p
    · subst hi
      rw [Function.update_self, map_div₀, Valuation.map_neg, hS, ha, mul_div_cancel_left₀ _ hαp]
    · rw [Function.update_of_ne hi, hb]
  · have hc : ∀ c : K, ∑ i ∈ Finset.univ.erase p, a i * Function.update b p c i =
        ∑ i ∈ Finset.univ.erase p, a i * b i := fun c => Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self, hc,
      mul_div_cancel₀ _ hap]
    exact neg_add_cancel _

/-- The valuations of two orthogonal vectors of equal nonzero squared norm. -/
theorem exists_orthogonal_sum_sq_eq_val_iff (hv : ConvexVal v) (hs : Function.Surjective v)
    (hr : ∀ x : K, 0 ≤ x → ∃ y, y * y = x) (α β : ι → Γ) :
    (∃ a b : ι → K, (∀ i, v (a i) = α i) ∧ (∀ i, v (b i) = β i) ∧ ∑ i, a i * b i = 0 ∧
      ∑ i, a i * a i = ∑ i, b i * b i ∧ ∑ i, a i * a i ≠ 0) ↔
    (∃ i, α i ≠ 0) ∧ (∀ i, ∃ j, α i ≤ β j) ∧ (∀ i, ∃ j, β i ≤ α j) ∧
      ∀ i, α i * β i ≠ 0 → ∃ j, j ≠ i ∧ α i * β i ≤ α j * β j := by
  constructor
  · rintro ⟨a, b, ha, hb, h0, hn, hne⟩
    refine ⟨?_, fun i => ?_, fun i => ?_, fun i hi => ?_⟩
    · by_contra hcon
      refine hne (Finset.sum_eq_zero fun i _ => ?_)
      have hai : a i = 0 := (v.zero_iff).1 ((ha i).trans (not_not.1 fun hi => hcon ⟨i, hi⟩))
      rw [hai, mul_zero]
    · simpa only [ha, hb] using exists_val_le_of_sum_sq_eq mul_self_nonneg hv hn i
    · simpa only [ha, hb] using exists_val_le_of_sum_sq_eq mul_self_nonneg hv hn.symm i
    · have := exists_ne_val_le_of_sum_eq_zero (v := v) h0 (i := i)
      simp only [_root_.map_mul, ha, hb] at this
      exact this hi
  · rintro ⟨⟨i₀, hi₀⟩, hαβ, hβα, h⟩
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨a, b, ha, hb, h0⟩ := exists_orthogonal_val_eq hv hs h
    obtain ⟨p, hp, hpm⟩ := exists_val_sum_sq mul_self_nonneg hv a
    obtain ⟨q, hq, hqm⟩ := exists_val_sum_sq mul_self_nonneg hv b
    have hpq : v (a p) = v (b q) := by
      apply le_antisymm
      · obtain ⟨j, hj⟩ := hαβ p
        rw [ha]
        exact hj.trans (by rw [← hb]; exact hqm j)
      · obtain ⟨j, hj⟩ := hβα q
        rw [hb]
        exact hj.trans (by rw [← ha]; exact hpm j)
    have hp0 : v (a p) ≠ 0 := fun hz => hi₀ (by
      rw [← ha i₀]
      exact le_antisymm (hz ▸ hpm i₀) zero_le)
    have hA : v (∑ i, a i * a i) ≠ 0 := by
      rw [hp]
      exact pow_ne_zero 2 hp0
    have hB : v (∑ i, b i * b i) ≠ 0 := by
      rw [hq, ← hpq]
      exact pow_ne_zero 2 hp0
    have hB' : ∑ i, b i * b i ≠ 0 := (v.ne_zero_iff).1 hB
    obtain ⟨r, hrr⟩ := hr ((∑ i, a i * a i) / ∑ i, b i * b i)
      (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
    have hvr : v r = 1 := by
      have h1 : v r ^ 2 = 1 ^ 2 := by
        rw [sq, ← _root_.map_mul, hrr, map_div₀, hp, hq, hpq, one_pow]
        exact div_self (pow_ne_zero 2 (hpq ▸ hp0))
      exact (pow_left_inj₀ zero_le zero_le two_ne_zero).1 h1
    refine ⟨a, fun i => r * b i, ha, fun i => by rw [_root_.map_mul, hvr, one_mul, hb], ?_, ?_,
      (v.ne_zero_iff).1 hA⟩
    · rw [Finset.sum_congr rfl fun i _ => mul_left_comm (a i) r (b i), ← Finset.mul_sum, h0,
        mul_zero]
    · rw [Finset.sum_congr rfl fun i _ => mul_mul_mul_comm r (b i) r (b i), ← Finset.mul_sum, hrr,
        div_mul_cancel₀ _ hB']

end Finite

section Sedenion

variable {K : Type u} [Field K] [StarRing K] {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ}

section Partial

variable [PartialOrder K] [IsOrderedAddMonoid K]

omit [StarRing K] in
/-- The squared norm has the valuation `nrm x ^ 2`, since a sum of nonnegative elements has no
cancellation. -/
theorem val_dot_self (hsq : ∀ x : K, 0 ≤ x * x) (hv : ConvexVal v) :
    ∀ (n : ℕ) (x : Tower K n), v (dot n x x) = nrm v n x ^ 2
  | 0, x => by
    change v ((show K from x) * (show K from x)) = v (show K from x) ^ 2
    rw [_root_.map_mul, sq]
  | n + 1, x => by
    obtain ⟨a, b⟩ := x
    change v (dot n a a + dot n b b) = max (nrm v n a) (nrm v n b) ^ 2
    have ha := dot_self_nonneg hsq n a
    have hb := dot_self_nonneg hsq n b
    have h : v (dot n a a + dot n b b) = max (v (dot n a a)) (v (dot n b b)) :=
      le_antisymm (v.map_add _ _) (max_le (hv _ _ ha (le_add_of_nonneg_right hb))
        (hv _ _ hb (le_add_of_nonneg_left ha)))
    rw [h, val_dot_self hsq hv n a, val_dot_self hsq hv n b]
    exact (Monotone.map_max (f := fun t : Γ => t ^ 2) fun _ _ h =>
      pow_le_pow_left₀ zero_le h 2).symm

variable [TrivialStar K]

/-- The octonion halves of a zero divisor of the sedenions have equal norm. -/
theorem nrm_halves_eq_of_isLeftZeroDivisor (hsq : ∀ x : K, 0 ≤ x * x) (hv : ConvexVal v)
    {a b : Tower K 3}
    (h : (mk a b : Tower K 4) ≠ 0 ∧ ∃ x : Tower K 4, x ≠ 0 ∧ mk a b * x = 0) :
    nrm v 3 a = nrm v 3 b := by
  obtain ⟨-, -, -, hab, -⟩ := (mk_isLeftZeroDivisor_iff hsq a b).1 h
  have h1 := congrArg v hab
  rw [val_dot_self hsq hv, val_dot_self hsq hv] at h1
  exact (pow_left_inj₀ zero_le zero_le two_ne_zero).1 h1

/-- In a vanishing product of nonzero sedenions the halves of each factor have equal norm. -/
theorem nrm_halves_eq_of_mul_eq_zero (hsq : ∀ x : K, 0 ≤ x * x) (hv : ConvexVal v)
    {a b c d : Tower K 3} (hu : (mk a b : Tower K 4) ≠ 0) (hw : (mk c d : Tower K 4) ≠ 0)
    (h : mk a b * mk c d = 0) : nrm v 3 a = nrm v 3 b ∧ nrm v 3 c = nrm v 3 d :=
  ⟨nrm_halves_eq_of_isLeftZeroDivisor hsq hv ⟨hu, _, hw, h⟩,
    nrm_halves_eq_of_isLeftZeroDivisor hsq hv ⟨hw, _, hu, mul_eq_zero_rev hsq h⟩⟩

end Partial

variable [TrivialStar K]

/-- The coordinate valuations of the zero divisors of the sedenions: the two real coordinates
vanish, the halves have the same largest valuation, which is not zero, and the largest product of
corresponding valuations is attained twice or is zero. -/
theorem exists_isLeftZeroDivisor_val_iff [LinearOrder K] [IsStrictOrderedRing K]
    (hv : ConvexVal v) (hs : Function.Surjective v)
    (hr : ∀ x : K, 0 ≤ x → ∃ y, y * y = x) (α β : BitVec 3 → Γ) :
    (∃ a b : Tower K 3, ((mk a b : Tower K 4) ≠ 0 ∧ ∃ x : Tower K 4, x ≠ 0 ∧ mk a b * x = 0) ∧
      (∀ i, v ((basis K 3).repr a i) = α i) ∧ ∀ i, v ((basis K 3).repr b i) = β i) ↔
    (α 0#3 = 0 ∧ β 0#3 = 0) ∧ (∃ i, α i ≠ 0) ∧ (∀ i, ∃ j, α i ≤ β j) ∧ (∀ i, ∃ j, β i ≤ α j) ∧
      ∀ i, α i * β i ≠ 0 → ∃ j, j ≠ i ∧ α i * β i ≤ α j * β j := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    obtain ⟨ra, rb, h0, hn, hne⟩ := (mk_isLeftZeroDivisor_iff mul_self_nonneg a b).1 h
    rw [re_eq_repr_zero] at ra rb
    rw [dot_eq_sum_repr] at h0 hne
    rw [dot_eq_sum_repr, dot_eq_sum_repr] at hn
    refine ⟨⟨by rw [← ha, ra, _root_.map_zero], by rw [← hb, rb, _root_.map_zero]⟩, ?_⟩
    exact (exists_orthogonal_sum_sq_eq_val_iff hv hs hr α β).1
      ⟨(basis K 3).repr a, (basis K 3).repr b, ha, hb, h0, hn, hne⟩
  · rintro ⟨⟨hα, hβ⟩, h⟩
    obtain ⟨a, b, ha, hb, h0, hn, hne⟩ := (exists_orthogonal_sum_sq_eq_val_iff hv hs hr α β).2 h
    have hrep : ∀ f : BitVec 3 → K, ⇑((basis K 3).repr ((basis K 3).equivFun.symm f)) = f :=
      fun f => by rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    refine ⟨(basis K 3).equivFun.symm a, (basis K 3).equivFun.symm b,
      (mk_isLeftZeroDivisor_iff mul_self_nonneg _ _).2 ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [re_eq_repr_zero, hrep]
      exact (v.zero_iff).1 ((ha _).trans hα)
    · rw [re_eq_repr_zero, hrep]
      exact (v.zero_iff).1 ((hb _).trans hβ)
    · rw [dot_eq_sum_repr, hrep, hrep, h0]
    · rw [dot_eq_sum_repr, dot_eq_sum_repr, hrep, hrep, hn]
    · rwa [dot_eq_sum_repr, hrep]
    · intro i
      rw [hrep, ha]
    · intro i
      rw [hrep, hb]

/-- Over every nontrivial star ring there is, at every level `k ≥ 4`, a vanishing product whose
right factor is imaginary. -/
theorem exists_mul_eq_zero_star_eq_neg (R : Type*) [NonAssocRing R] [StarRing R] [Nontrivial R]
    {k : ℕ} (hk : 4 ≤ k) : ∃ z y : Tower R k, z ≠ 0 ∧ y ≠ 0 ∧ star y = -y ∧ z * y = 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨_, _, e_add_e_ne_zero (k := 3) (p := 1#4) (q := 10#4) (by decide) (by decide),
      e_add_e_ne_zero (k := 3) (p := 5#4) (q := 14#4) (by decide) (by decide), ?_,
      sedenion_e1_add_e10_mul_e5_add_e14⟩
    rw [star_add, star_e, star_e, ite_eq_right (by decide), ite_eq_right (by decide), neg_add]
  | succ k _ ih =>
    obtain ⟨z, y, hz, hy, hs, h⟩ := ih
    refine ⟨mk z 0, mk y 0, fun h0 => hz ?_, fun h0 => hy ?_, ?_, ?_⟩
    · exact (mk_inj.1 (h0.trans (zero_eq_mk k))).1
    · exact (mk_inj.1 (h0.trans (zero_eq_mk k))).1
    · change mk (star y) (-0) = mk (-y) (-0)
      rw [hs]
    · rw [mk_zero_mul_mk_zero, h, zero_eq_mk]

/-- From level 5 on the half norms of a zero divisor are arbitrary, apart from both being zero:
when `z * y = 0` at level `k ≥ 4` with `y` imaginary, every `mk (r • z) (s • z)` annihilates
`mk y 0`, and a surjective valuation gives `r` and `s` the values required. -/
theorem exists_isLeftZeroDivisor_nrm_halves (hs : Function.Surjective v) {k : ℕ} (hk : 4 ≤ k)
    {γ δ : Γ} (h : γ ≠ 0 ∨ δ ≠ 0) :
    ∃ a b : Tower K k, nrm v k a = γ ∧ nrm v k b = δ ∧ (mk a b : Tower K (k + 1)) ≠ 0 ∧
      ∃ x : Tower K (k + 1), x ≠ 0 ∧ mk a b * x = 0 := by
  obtain ⟨z, y, hz, hy, hsy, hzy⟩ := exists_mul_eq_zero_star_eq_neg K hk
  have hn : nrm v k z ≠ 0 := fun h0 => hz ((nrm_eq_zero_iff k z).1 h0)
  obtain ⟨r, hr⟩ := hs (γ / nrm v k z)
  obtain ⟨s, hs'⟩ := hs (δ / nrm v k z)
  have ha : nrm v k (r • z) = γ := by rw [nrm_smul, hr, div_mul_cancel₀ _ hn]
  have hb : nrm v k (s • z) = δ := by rw [nrm_smul, hs', div_mul_cancel₀ _ hn]
  refine ⟨r • z, s • z, ha, hb, fun h0 => ?_, mk y 0, fun h0 => ?_, ?_⟩
  · rw [zero_eq_mk, mk_inj] at h0
    rcases h with h | h
    · exact h (by rw [← ha, h0.1, (nrm_eq_zero_iff k _).2 rfl])
    · exact h (by rw [← hb, h0.2, (nrm_eq_zero_iff k _).2 rfl])
  · rw [zero_eq_mk, mk_inj] at h0
    exact hy h0.1
  · rw [mk_mul_mk, hsy, smul_mul_assoc', mul_neg, smul_mul_assoc', hzy, smul_zero, smul_zero,
      neg_zero, zero_mul, add_zero, star_zero, zero_mul, sub_zero, zero_eq_mk]

end Sedenion

end Tower

end CayleyDickson
