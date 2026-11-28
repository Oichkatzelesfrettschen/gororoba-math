/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AnnihilatorBound

/-!
# Common kernels of real Cayley-Dickson elements have even dimension

Convention: the product of `Tower ℝ k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`, and
`i = mk 0 1` is the adjoined unit of level `j + 1`.

Left multiplication by `i` squares to `-1` (`Tower.iota_mul_iota_mul`). It carries the kernel of
left multiplication by every `x` of level `j + 1` into itself: for `x = 0` or `y = 0` the claim is
immediate, and otherwise `x y = 0` makes the halves of `x` imaginary
(`Tower.re_halves_eq_zero_of_mk_mul_eq_zero`, Lemma 9.5 of Biss, Dugger and Isaksen, Large
annihilators in Cayley-Dickson algebras, arXiv:math/0511691), so Lemma 9.6 of the paper
(`Tower.mul_cs_mul_eq_zero`) applies. A finite-dimensional real space with an operator `J` of square
`-1` has even dimension, since `det J ^ 2 = (-1) ^ dim` and a real square is nonnegative. The common
kernel of any two elements is an intersection of invariant subspaces and so carries such a `J`.

At the sedenions, level `4`, the common kernel of the halves `p` and `q` of a point `(p, q)` of
level `5` therefore never has odd dimension. Row A5-671 of the findings ledger of gororoba-quantum
(`docs/evidence/a5-exceptional-fibers/ledger.tsv`) states the evenness from the same complex
structure; the paper derives it in Lemma 9.9 and Proposition 9.10.

## Main results

* `Module.even_finrank_of_mul_self_eq_neg_one`: a linear operator of square `-1` on a
  finite-dimensional space over an ordered field forces even dimension.
* `CayleyDickson.Tower.mul_iota_mul_eq_zero_of_mul_eq_zero`: over the reals, `x y = 0` implies
  `x (i y) = 0` at every level `j + 1`.
* `CayleyDickson.Tower.even_finrank_ker_mulLeft_inf`: the common kernel of any two real elements of
  level `j + 1` has even dimension.
-/

@[expose] public section

namespace Module

/-- A linear operator of square `-1` on a finite-dimensional space over an ordered field forces the
dimension to be even: `det J * det J = det (-1) = (-1) ^ dim`, and a square is nonnegative. -/
theorem even_finrank_of_mul_self_eq_neg_one {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (J : V →ₗ[K] V) (hJ : J * J = -1) : Even (finrank K V) := by
  have hd1 : LinearMap.det (-1 : V →ₗ[K] V) = (-1 : K) ^ finrank K V := by
    rw [← LinearMap.det_toMatrix (Module.finBasis K V), map_neg, LinearMap.toMatrix_one,
      Matrix.det_neg]
    simp
  have hd : LinearMap.det J * LinearMap.det J = (-1 : K) ^ finrank K V := by
    rw [← map_mul, hJ, hd1]
  by_contra hne
  rw [Nat.not_even_iff_odd] at hne
  rw [hne.neg_one_pow] at hd
  have hnn : (0 : K) ≤ LinearMap.det J * LinearMap.det J := mul_self_nonneg _
  rw [hd] at hnn
  exact absurd hnn (by norm_num)

end Module

namespace CayleyDickson

namespace Tower

open Module

/-- Over the reals, the kernel of left multiplication by any element of level `j + 1` is invariant
under left multiplication by the adjoined unit `i = mk 0 1`. -/
theorem mul_iota_mul_eq_zero_of_mul_eq_zero {j : ℕ} {x y : Tower ℝ (j + 1)} (hxy : x * y = 0) :
    x * (mk (0 : Tower ℝ j) 1 * y) = 0 := by
  by_cases hx : x = 0
  · rw [hx, zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, mul_zero]
  obtain ⟨p, q, rfl⟩ : ∃ p q : Tower ℝ j, x = mk p q := ⟨_, _, rfl⟩
  obtain ⟨c, d, rfl⟩ : ∃ c d : Tower ℝ j, y = mk c d := ⟨_, _, rfl⟩
  obtain ⟨hp, hq, -, -⟩ :=
    re_halves_eq_zero_of_mk_mul_eq_zero (fun t : ℝ => mul_self_nonneg t) hxy hx hy
  have h :=
    mul_cs_mul_eq_zero (star_eq_neg_of_re_eq_zero hp) (star_eq_neg_of_re_eq_zero hq) hxy 0 1
  have hc : (cs 0 1 : Tower ℝ (j + 1)) = mk (0 : Tower ℝ j) 1 := by
    simp only [cs, zero_smul, zero_add, one_smul]
  rwa [hc] at h

/-- The common kernel of left multiplication by any two real elements of level `j + 1` has even
dimension: left multiplication by the adjoined unit restricts to it as an operator of square
`-1`. -/
theorem even_finrank_ker_mulLeft_inf {j : ℕ} (a b : Tower ℝ (j + 1)) :
    Even (finrank ℝ
      ↥(LinearMap.ker (mulLeft ℝ (j + 1) a) ⊓ LinearMap.ker (mulLeft ℝ (j + 1) b))) := by
  set S := LinearMap.ker (mulLeft ℝ (j + 1) a) ⊓ LinearMap.ker (mulLeft ℝ (j + 1) b)
  have hS : ∀ y ∈ S, mulLeft ℝ (j + 1) (mk (0 : Tower ℝ j) 1) y ∈ S := by
    intro y hy
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, mulLeft_apply, mulLeft_apply]
      at hy ⊢
    exact ⟨mul_iota_mul_eq_zero_of_mul_eq_zero hy.1, mul_iota_mul_eq_zero_of_mul_eq_zero hy.2⟩
  refine even_finrank_of_mul_self_eq_neg_one
    ((mulLeft ℝ (j + 1) (mk (0 : Tower ℝ j) 1)).restrict hS) ?_
  ext y
  simp [iota_mul_iota_mul]

end Tower

end CayleyDickson
