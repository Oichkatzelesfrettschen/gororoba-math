/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AnnihilatorBound
public import GororobaMath.CayleyDickson.DoublingUnit

/-!
# Common kernels of Cayley-Dickson elements have even dimension

Convention: the product of `Tower K k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`, and
`i = mk 0 1` is the adjoined unit of level `j + 1`. The coefficients carry a trivial star, an
order compatible with addition, and the hypothesis `hsq` that squares are nonnegative, as in
`GororobaMath.CayleyDickson.AnnihilatorBound`.

Left multiplication by `i` squares to `-1` (`CayleyDickson.unit_mul_unit_mul`). It carries the
kernel of left multiplication by every `x` of level `j + 1` into itself: for `x = 0` or `y = 0`
the claim is immediate, and otherwise `x y = 0` makes the halves of `x` imaginary
(`Tower.re_halves_eq_zero_of_mk_mul_eq_zero`, Lemma 9.5 of Biss, Dugger and Isaksen, Large
annihilators in Cayley-Dickson algebras, arXiv:math/0511691), so the doubling unit preserves the
kernel (`CayleyDickson.mul_unit_mul_eq_zero`, the case `alpha = i_n` of Lemma 9.6). A
finite-dimensional space over a field in which `-1` is not a square, with an operator `J` of
square `-1`, has even dimension, since `det J ^ 2 = (-1) ^ dim`. The common kernel of any family
of elements is an intersection of invariant subspaces and so carries such a `J`.

In the paper the evenness of an annihilator and of an intersection of annihilators follows from
Lemma 9.6 (`Ann x` is a `C_n`-vector space); Lemma 9.9 bounds `dim Ann (a, b)` by
`2 ^ (n - 1) - 2 + dim (Ann a n Ann b)`, and Proposition 9.10 bounds `dim Ann x` by
`2 ^ n - 4 n + 4`, which is `4` at the sedenions. Row A5-671 of the findings ledger of
gororoba-quantum (`docs/evidence/a5-exceptional-fibers/ledger.tsv`) states that the common kernel
of two sedenions has dimension 0, 2 or 4.

## Main results

* `Module.even_finrank_of_mul_self_eq_neg_one`: a linear operator of square `-1` on a
  finite-dimensional space over a field in which `-1` is not a square forces even dimension.
* `CayleyDickson.Tower.mul_iota_mul_eq_zero_of_mul_eq_zero`: `x y = 0` implies `x (i y) = 0` at
  every level `j + 1`.
* `CayleyDickson.Tower.even_finrank_iInf_ker_mulLeft`: the common kernel of any family of elements
  of level `j + 1` over a field has even dimension; `even_finrank_ker_mulLeft_inf` is the case of
  two elements.
* `CayleyDickson.Tower.finrank_ker_mulLeft_mk_le_sub_two_add_inf`: Lemma 9.9 of the paper,
  `dim Ann (a, b) ≤ 2 ^ (j + 1) - 2 + dim (Ann a n Ann b)` for a nonzero pair of level `j + 2`.
* `CayleyDickson.Tower.finrank_ker_mulLeft_inf_sedenion`: at the sedenions, for `p` or `q`
  nonzero, the common kernel has dimension 0, 2 or 4.

The generalizations beyond the reals, the field hypothesis of the determinant lemma, the indexed
intersection and the last two corollaries were compiled first by the red team of the change
(gororoba-math pull request 155).
-/

@[expose] public section

namespace Module

/-- A linear operator of square `-1` on a finite-dimensional space over a field in which `-1` is not
a square forces the dimension to be even: `det J * det J = det (-1) = (-1) ^ dim`. -/
theorem even_finrank_of_mul_self_eq_neg_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hnsq : ∀ c : K, c * c ≠ -1) (J : V →ₗ[K] V) (hJ : J * J = -1) :
    Even (finrank K V) := by
  have hd1 : LinearMap.det (-1 : V →ₗ[K] V) = (-1 : K) ^ finrank K V := by
    rw [show (-1 : V →ₗ[K] V) = (-1 : K) • (1 : V →ₗ[K] V) by simp, LinearMap.det_smul, map_one,
      mul_one]
  have hd : LinearMap.det J * LinearMap.det J = (-1 : K) ^ finrank K V := by
    rw [← map_mul, hJ, hd1]
  by_contra hne
  rw [Nat.not_even_iff_odd] at hne
  rw [hne.neg_one_pow] at hd
  exact hnsq (LinearMap.det J) hd

end Module

namespace CayleyDickson

namespace Tower

open Module

/-- With nonnegative squares, the kernel of left multiplication by any element of level `j + 1` is
invariant under left multiplication by the adjoined unit `i = mk 0 1`. -/
theorem mul_iota_mul_eq_zero_of_mul_eq_zero {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    [PartialOrder R] [IsOrderedAddMonoid R] [NoZeroDivisors R] (hsq : ∀ t : R, 0 ≤ t * t)
    {j : ℕ} {x y : Tower R (j + 1)} (hxy : x * y = 0) :
    x * (mk (0 : Tower R j) 1 * y) = 0 := by
  by_cases hx : x = 0
  · rw [hx, zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, mul_zero]
  obtain ⟨p, q, rfl⟩ : ∃ p q : Tower R j, x = mk p q := ⟨_, _, rfl⟩
  obtain ⟨c, d, rfl⟩ : ∃ c d : Tower R j, y = mk c d := ⟨_, _, rfl⟩
  obtain ⟨hp, hq, -, -⟩ := re_halves_eq_zero_of_mk_mul_eq_zero hsq hxy hx hy
  exact CayleyDickson.mul_unit_mul_eq_zero (star_eq_neg_of_re_eq_zero hp)
    (star_eq_neg_of_re_eq_zero hq) hxy

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K] [PartialOrder K]
  [IsOrderedAddMonoid K]

omit [StarRing K] [TrivialStar K] in
/-- With nonnegative squares, `-1` is not a square. -/
theorem mul_self_ne_neg_one (hsq : ∀ t : K, 0 ≤ t * t) (c : K) : c * c ≠ -1 := by
  intro hc
  have h01 : (0 : K) ≤ 1 := by simpa using hsq 1
  have hneg : (-1 : K) < 0 := neg_lt_zero.2 (lt_of_le_of_ne h01 (Ne.symm one_ne_zero))
  exact not_lt_of_ge (hsq c) (hc ▸ hneg)

/-- The common kernel of left multiplication by any family of elements of level `j + 1` has even
dimension: left multiplication by the adjoined unit restricts to it as an operator of square
`-1`. -/
theorem even_finrank_iInf_ker_mulLeft (hsq : ∀ t : K, 0 ≤ t * t) {j : ℕ} {ι : Type*}
    (a : ι → Tower K (j + 1)) :
    Even (finrank K ↥(⨅ i, LinearMap.ker (mulLeft K (j + 1) (a i)))) := by
  set S := ⨅ i, LinearMap.ker (mulLeft K (j + 1) (a i))
  have hS : ∀ y ∈ S, mulLeft K (j + 1) (mk (0 : Tower K j) 1) y ∈ S := by
    intro y hy
    rw [Submodule.mem_iInf] at hy ⊢
    exact fun i => mul_iota_mul_eq_zero_of_mul_eq_zero hsq (hy i)
  refine even_finrank_of_mul_self_eq_neg_one (mul_self_ne_neg_one hsq)
    ((mulLeft K (j + 1) (mk (0 : Tower K j) 1)).restrict hS) ?_
  ext y
  exact CayleyDickson.unit_mul_unit_mul y.1

/-- The common kernel of left multiplication by two elements of level `j + 1` has even
dimension. -/
theorem even_finrank_ker_mulLeft_inf (hsq : ∀ t : K, 0 ≤ t * t) {j : ℕ} (a b : Tower K (j + 1)) :
    Even (finrank K
      ↥(LinearMap.ker (mulLeft K (j + 1) a) ⊓ LinearMap.ker (mulLeft K (j + 1) b))) := by
  have h := even_finrank_iInf_ker_mulLeft hsq (fun t : Bool => if t then a else b)
  rwa [iInf_bool_eq] at h

/-- Lemma 9.9 of Biss, Dugger and Isaksen: for a nonzero pair `(a, b)` of level `j + 2`,
`dim Ann (a, b) ≤ 2 ^ (j + 1) - 2 + dim (Ann a n Ann b)`; both dimensions are even, which
sharpens `finrank_ker_mulLeft_mk_le_add_inf` by one. -/
theorem finrank_ker_mulLeft_mk_le_sub_two_add_inf (hsq : ∀ t : K, 0 ≤ t * t) {j : ℕ}
    {a b : Tower K (j + 1)} (h : mk a b ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K (j + 1 + 1) (mk a b))) ≤
      2 ^ (j + 1) - 2 + finrank K (↥(LinearMap.ker (mulLeft K (j + 1) a) ⊓
        LinearMap.ker (mulLeft K (j + 1) b) : Submodule K (Tower K (j + 1)))) := by
  have hle := finrank_ker_mulLeft_mk_le_add_inf hsq h
  have hev1 : Even (finrank K (LinearMap.ker (mulLeft K (j + 1 + 1) (mk a b)))) := by
    have := even_finrank_iInf_ker_mulLeft hsq (j := j + 1) (fun _ : Unit => mk a b)
    rwa [iInf_const] at this
  have hev2 := even_finrank_ker_mulLeft_inf hsq a b
  have h2pow : 2 ≤ 2 ^ (j + 1) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  rcases hev1 with ⟨m, hm⟩
  rcases hev2 with ⟨n, hn⟩
  omega

/-- At the sedenions, the common kernel of left multiplication by `p` and `q`, not both zero, has
dimension 0, 2 or 4: it is even, and Proposition 9.10 bounds the kernel of a nonzero element by
`4`. -/
theorem finrank_ker_mulLeft_inf_sedenion {p q : Tower ℝ 4} (h : p ≠ 0 ∨ q ≠ 0) :
    finrank ℝ ↥(LinearMap.ker (mulLeft ℝ 4 p) ⊓ LinearMap.ker (mulLeft ℝ 4 q)) = 0 ∨
      finrank ℝ ↥(LinearMap.ker (mulLeft ℝ 4 p) ⊓ LinearMap.ker (mulLeft ℝ 4 q)) = 2 ∨
      finrank ℝ ↥(LinearMap.ker (mulLeft ℝ 4 p) ⊓ LinearMap.ker (mulLeft ℝ 4 q)) = 4 := by
  set d := finrank ℝ ↥(LinearMap.ker (mulLeft ℝ 4 p) ⊓ LinearMap.ker (mulLeft ℝ 4 q))
  have hev : Even d := even_finrank_ker_mulLeft_inf (fun t : ℝ => mul_self_nonneg t) (j := 3) p q
  have hle : d ≤ 4 := by
    rcases h with hp | hq
    · have h1 := finrank_ker_mulLeft_add_le (n := 4) (by norm_num) p hp
      have h2 : d ≤ finrank ℝ (LinearMap.ker (mulLeft ℝ 4 p)) := Submodule.finrank_mono inf_le_left
      omega
    · have h1 := finrank_ker_mulLeft_add_le (n := 4) (by norm_num) q hq
      have h2 : d ≤ finrank ℝ (LinearMap.ker (mulLeft ℝ 4 q)) := Submodule.finrank_mono inf_le_right
      omega
  rcases hev with ⟨m, hm⟩
  omega

end Tower

end CayleyDickson
