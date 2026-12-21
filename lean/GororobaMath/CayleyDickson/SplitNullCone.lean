/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlternativeIdentities
public import GororobaMath.CayleyDickson.LeftMulMatrix
public import GororobaMath.CayleyDickson.OctonionMoufangLoop

/-!
# Nullity of left multiplication: the dimension bound and the split null cone

Convention: the product of `Tower K k` is the Cayley-Dickson product
`(a, b) (c, d) = (a c - star d b, d a + b star c)` of `GororobaMath.CayleyDickson.Basic`, with
the identity as the star of `K` and the basis `Tower.basis` indexed by `BitVec k`; `dot k` is
the trace form `Tower.dot`, the sum of coordinate products in that basis
(`Tower.dot_eq_sum_repr`), and `dot k a a` is the norm of `a`.

Over a field `K` with the identity as star, left multiplication by a nonzero element of
`Tower K k` has a kernel of dimension below `2 ^ k`, since it sends `1` to that element
(`Tower.finrank_ker_mulLeft_lt`). At levels up to 3 the trace form `dot k a a` is the norm, and
over a field in which `2 ≠ 0` a nonzero element of norm 0 has a kernel of dimension exactly half
of `2 ^ k` (`Tower.two_mul_finrank_ker_mulLeft_of_dot_self_eq_zero`). Such elements exist when
the algebra splits: over the complex numbers at levels 1 to 3, and over a finite field of odd order
at levels 2 and 3, and at level 1 when `-1` is a square. Over an ordered field the norm of a
nonzero element is positive and the kernel is `0` (`Tower.eq_zero_of_mul_eq_zero_of_le_three`).

The proof reads the kernel of `L a` as the range of `L (star a)`. The left inverse property
`star x * (x * y) = dot k x x • y` (`Tower.star_mul_mul_of_le_three`) applied to `star a`
puts that range in the kernel. Its polarization
`star a * (b * y) + star b * (a * y) = (2 * dot k a b) • y` with `b` a basis unit on which `a`
has a nonzero coordinate gives the converse. The matrix of `L (star a)` is the transpose of the
matrix of `L a` (`Tower.toMatrix_mulLeft_star`), so both maps have the same rank, and rank plus
nullity gives the half.

## Main results

* `Tower.finrank_ker_mulLeft_lt`: `finrank ker (L a) < 2 ^ k` for `a ≠ 0`, at every level.
* `Tower.star_mul_mul_add_of_le_three`: the polarized left inverse property at levels up to 3.
* `Tower.ker_mulLeft_eq_range_star_of_dot_self_eq_zero`: `ker (L a) = range (L (star a))` for a
  nonzero `a` of norm 0.
* `Tower.two_mul_finrank_ker_mulLeft_of_dot_self_eq_zero`: `2 * finrank ker (L a) = 2 ^ k`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Module

universe u

section Ring

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The polarized left inverse property at levels up to 3. -/
theorem star_mul_mul_add_of_le_three (hk : k ≤ 3) (a b y : Tower R k) :
    star a * (b * y) + star b * (a * y) = (2 * dot k a b) • y := by
  have h := star_mul_mul_of_le_three hk (a + b) y
  have hdot : dot k (a + b) (a + b) = dot k a a + 2 * dot k a b + dot k b b := by
    rw [dot_add_left, dot_add_right, dot_add_right, dot_comm k b a]
    ring
  have hexp : star (a + b) * ((a + b) * y) =
      star a * (a * y) + star b * (b * y) + (star a * (b * y) + star b * (a * y)) := by
    rw [star_add, add_mul a b y, add_mul, mul_add, mul_add]
    abel
  rw [hexp, hdot, star_mul_mul_of_le_three hk a y, star_mul_mul_of_le_three hk b y] at h
  calc star a * (b * y) + star b * (a * y)
      = (dot k a a • y + dot k b b • y + (star a * (b * y) + star b * (a * y))) -
          (dot k a a • y + dot k b b • y) := by abel
    _ = (dot k a a + 2 * dot k a b + dot k b b) • y - (dot k a a • y + dot k b b • y) := by
          rw [h]
    _ = (2 * dot k a b) • y := by
          rw [add_smul, add_smul]
          abel

end Ring

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- Left multiplication by a nonzero element has a kernel of dimension below `2 ^ k`, at every
level, since it sends `1` to that element. -/
theorem finrank_ker_mulLeft_lt {a : Tower K k} (ha : a ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K k a)) < 2 ^ k := by
  rw [← finrank_eq K k]
  refine Submodule.finrank_lt fun h => ha ?_
  have h1 : (1 : Tower K k) ∈ LinearMap.ker (mulLeft K k a) := h ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, mulLeft_apply, mul_one] at h1
  exact h1

/-- At levels up to 3, the kernel of left multiplication by a nonzero element of norm 0 is the
range of left multiplication by its star, over a field in which `2 ≠ 0`. -/
theorem ker_mulLeft_eq_range_star_of_dot_self_eq_zero (hk : k ≤ 3) (h2 : (2 : K) ≠ 0)
    {a : Tower K k} (ha : a ≠ 0) (hN : dot k a a = 0) :
    LinearMap.ker (mulLeft K k a) = LinearMap.range (mulLeft K k (star a)) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ : ∃ i, (basis K k).repr a i ≠ 0 := by
      have hr : (basis K k).repr a ≠ 0 := fun h => ha ((basis K k).repr.map_eq_zero_iff.1 h)
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hr
      exact ⟨i, by simpa using hi⟩
    have hc : 2 * dot k a (e K k i) ≠ 0 := mul_ne_zero h2 (by rwa [dot_e_right])
    intro y hy
    rw [LinearMap.mem_ker, mulLeft_apply] at hy
    have hpol := star_mul_mul_add_of_le_three hk a (e K k i) y
    rw [hy, mul_zero, add_zero] at hpol
    refine ⟨(2 * dot k a (e K k i))⁻¹ • (e K k i * y), ?_⟩
    rw [mulLeft_apply, mul_smul_comm', hpol, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, mulLeft_apply, mulLeft_apply]
    have h := star_mul_mul_of_le_three hk (star a) y
    rw [star_star, dot_star_self, hN, zero_smul] at h
    exact h

/-- At levels up to 3, over a field in which `2 ≠ 0`, left multiplication by a nonzero element of
norm 0 has a kernel of dimension half of `2 ^ k`. -/
theorem two_mul_finrank_ker_mulLeft_of_dot_self_eq_zero (hk : k ≤ 3) (h2 : (2 : K) ≠ 0)
    {a : Tower K k} (ha : a ≠ 0) (hN : dot k a a = 0) :
    2 * finrank K (LinearMap.ker (mulLeft K k a)) = 2 ^ k := by
  have hrank : ∀ f : Tower K k →ₗ[K] Tower K k,
      finrank K (LinearMap.range f) = (LinearMap.toMatrix (basis K k) (basis K k) f).rank :=
    fun f => by rw [Matrix.rank_eq_finrank_range_toLin _ (basis K k) (basis K k),
      Matrix.toLin_toMatrix]
  have hstar : finrank K (LinearMap.range (mulLeft K k (star a))) =
      finrank K (LinearMap.range (mulLeft K k a)) := by
    rw [hrank, hrank, toMatrix_mulLeft_star, Matrix.rank_transpose]
  have hsum := LinearMap.finrank_range_add_finrank_ker (mulLeft K k a)
  rw [finrank_eq K k] at hsum
  rw [ker_mulLeft_eq_range_star_of_dot_self_eq_zero hk h2 ha hN] at hsum ⊢
  omega

end Tower

end CayleyDickson
