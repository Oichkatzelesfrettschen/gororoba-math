/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.CzMatrix
public import GororobaMath.CayleyDickson.Kaplansky
public import GororobaMath.CayleyDickson.LeftMulMatrix
public import GororobaMath.CayleyDickson.PureDoublingTransport
public import GororobaMath.CayleyDickson.TraceForm

/-!
# The dot product on the kernel of the pure part of left multiplication

Convention: the product of `Tower R k` is `(a, b) (c, d) = (a c - star d b, d a + b star c)`
over a commutative ring whose star is the identity, `Tower.dot` is the bilinear sum of the
products of corresponding coordinates, and `mk 0 1` is the newest unit of level `k + 1`, the
basis element of index `2 ^ k`. The coordinate of `v` there is `dot (k + 1) (mk 0 1) v`.

For a pure `z` the matrix `C_z` (`Tower.czMatrix`) is the pure part of left multiplication by `z`
on pure elements. A pure `v` lies in its kernel exactly when `z * v` is a multiple of `1`, the
predicate `Tower.InPureKernel z v`.

## Main results

* `Tower.inPureKernel_iff`: the predicate is the kernel of `czMatrix z`.
* `Tower.mul_mul_newest`: `z (z u) = -(z . z) u` for a pure `z` and the newest unit `u`.
* `Tower.InPureKernel.top_mul_dot`, `Tower.InPureKernel.top_mul_dot_self`: with `s` and `v_s` the
  newest coordinates of `z` and of a kernel vector `v`, `s (z . v) = v_s (z . z)` and
  `s (v . v) = v_s (z . v)`, at every level and over every commutative ring.
* `Tower.InPureKernel.sq_top_mul_dot`: without zero divisors and with `2 ≠ 0`, any two kernel
  vectors satisfy `s ^ 2 (u . v) = (z . z) u_s v_s`.
* `Tower.InPureKernel.newest_row_sq_eq_zero`: if also `s ≠ 0`, the row of the newest index in the
  square of the bivector matrix `P = u vᵀ - v uᵀ` is zero.

The hypothesis `s ≠ 0` stands in place of any condition on the rank of `C_z`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

open Matrix

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The pure element `v` lies in the kernel of the pure part of left multiplication by `z`: the
product `z * v` is a multiple of `1`. -/
def InPureKernel (z v : Tower R k) : Prop :=
  re k v = 0 ∧ ∃ r : R, z * v = r • (1 : Tower R k)

/-- A nonzero coordinate of `z * v` for a pure `v` is that of `czMatrix z` on the coordinates of
`v`. -/
theorem czMatrix_mulVec_eq_repr_mul (z : Tower R k) {v : Tower R k} (hv : re k v = 0)
    (r : NonzeroIndex k) :
    (czMatrix z *ᵥ fun c : NonzeroIndex k => (basis R k).repr v c.1) r =
      (basis R k).repr (z * v) r.1 := by
  classical
  have h0 : (basis R k).repr v 0#k = 0 := by rw [← re_eq_repr_zero, hv]
  have hs : z * v = ∑ c, (basis R k).repr v c • (z * e R k c) := by
    conv_lhs => rw [← (basis R k).sum_repr v]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [mul_smul_comm', basis_apply]
  have h1 : (basis R k).repr (z * v) r.1 =
      ∑ c, (basis R k).repr v c * (basis R k).repr (z * e R k c) r.1 := by
    rw [hs, ← Module.Basis.coord_apply, map_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have h2 : ∑ c : {c : BitVec k // ¬c ≠ 0#k},
      (basis R k).repr v c.1 * (basis R k).repr (z * e R k c.1) r.1 = 0 :=
    Finset.sum_eq_zero fun c _ => by rw [not_not.1 c.2, h0, zero_mul]
  simp only [Matrix.mulVec, dotProduct, czMatrix]
  rw [h1, ← Fintype.sum_subtype_add_sum_subtype (fun c : BitVec k => c ≠ 0#k), h2, add_zero]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- The kernel of `czMatrix z` on the coordinates of pure elements is `InPureKernel z`. -/
theorem inPureKernel_iff {z v : Tower R k} (hv : re k v = 0) :
    InPureKernel z v ↔
      (czMatrix z *ᵥ fun c : NonzeroIndex k => (basis R k).repr v c.1) = 0 := by
  constructor
  · rintro ⟨-, r, h⟩
    funext c
    rw [czMatrix_mulVec_eq_repr_mul z hv, h, ← e_zero, map_smul, smul_apply, repr_e,
      ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm c.2)), smul_zero, Pi.zero_apply]
  · intro h
    refine ⟨hv, (basis R k).repr (z * v) 0#k, (basis R k).ext_elem fun c => ?_⟩
    rw [← e_zero, map_smul, smul_apply, repr_e, smul_eq_mul]
    by_cases hc : 0#k = c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), mul_one, hc]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), mul_zero,
        ← czMatrix_mulVec_eq_repr_mul z hv ⟨c, Ne.symm hc⟩, h, Pi.zero_apply]

omit [TrivialStar R] in
theorem dot_newest_mk (a b : Tower R k) : dot (k + 1) (mk 0 1) (mk a b) = re k b := by
  rw [dot_mk, dot_zero_left, zero_add, dot_comm, dot_one_right]

/-- Two left multiplications by a pure `z` scale the newest unit by `-(z . z)`. The identity
`z (z u) = (z z) u` holds for this unit at every level, without an alternative law. -/
theorem mul_mul_newest {z : Tower R (k + 1)} (hz : re (k + 1) z = 0) :
    z * (z * mk 0 1) = (-dot (k + 1) z z) • mk 0 1 := by
  obtain ⟨x, y⟩ := z
  change re k x = 0 at hz
  change mk x y * (mk x y * mk 0 1) = (-dot (k + 1) (mk x y) (mk x y)) • mk 0 1
  have hx := star_eq_neg_of_re_eq_zero hz
  have h1 := (mul_star_eq_dot k x).1
  rw [hx, mul_neg] at h1
  have h2 := (mul_star_eq_dot k y).1
  rw [mk_mul_mk, mk_mul_mk, smul_mk, mk_inj]
  simp only [mul_zero, star_one, one_mul, zero_sub, star_zero, add_zero, mul_neg, star_neg, hx,
    neg_mul, smul_zero, dot_mk, neg_add, add_smul, neg_smul]
  exact ⟨by abel, by rw [h2, ← h1]; abel⟩

namespace InPureKernel

section Ring

variable {z v w : Tower R k}

/-- For a pure `z` the relation is symmetric, since the star of `z * v` is `v * z`. -/
theorem symm (hz : re k z = 0) (hv : InPureKernel z v) : InPureKernel v z := by
  obtain ⟨hv, r, h⟩ := hv
  refine ⟨hz, r, ?_⟩
  have h1 := congrArg star h
  rwa [star_mul, star_smul', star_one, star_eq_neg_of_re_eq_zero hz,
    star_eq_neg_of_re_eq_zero hv, neg_mul_neg] at h1

omit [TrivialStar R] in
theorem add (hv : InPureKernel z v) (hw : InPureKernel z w) : InPureKernel z (v + w) := by
  obtain ⟨hv, r, hr⟩ := hv
  obtain ⟨hw, t, ht⟩ := hw
  exact ⟨by rw [re_add, hv, hw, add_zero], r + t, by rw [mul_add, hr, ht, add_smul]⟩

end Ring

section Newest

variable {z v : Tower R (k + 1)}

/-- The coordinate of a kernel vector along `z`: `s (z . v) = v_s (z . z)`. Both sides are the dot
product of `z v` with `z u` for the newest unit `u`. -/
theorem top_mul_dot (hz : re (k + 1) z = 0) (hv : InPureKernel z v) :
    dot (k + 1) (mk 0 1) z * dot (k + 1) z v =
      dot (k + 1) (mk 0 1) v * dot (k + 1) z z := by
  obtain ⟨hv, r, h⟩ := hv
  have sz := star_eq_neg_of_re_eq_zero hz
  have h1 := (dot_mul_adjoint (k + 1) z v (z * mk 0 1)).1
  rw [h, sz, neg_mul, mul_mul_newest hz, dot_neg_right, dot_smul_right, dot_smul_left,
    dot_comm (k + 1) 1, dot_one_right] at h1
  have h2 := (dot_mul_adjoint (k + 1) z (mk 0 1) 1).1
  rw [sz, mul_one, dot_neg_right, dot_one_right] at h2
  have h3 := (dot_mul_adjoint (k + 1) z v 1).1
  rw [h, sz, mul_one, dot_neg_right, dot_smul_left, dot_one_right, re_one, mul_one] at h3
  have h4 := dot_comm (k + 1) v z
  have h5 := dot_comm (k + 1) v (mk 0 1)
  rw [h2, h3, h4, h5] at h1
  linear_combination h1

/-- The square of a kernel vector: `s (v . v) = v_s (z . v)`, by symmetry of the relation. -/
theorem top_mul_dot_self (hz : re (k + 1) z = 0) (hv : InPureKernel z v) :
    dot (k + 1) (mk 0 1) z * dot (k + 1) v v =
      dot (k + 1) (mk 0 1) v * dot (k + 1) z v := by
  rw [← top_mul_dot hv.1 (hv.symm hz), dot_comm (k + 1) v z]

end Newest

section Domain

variable {K : Type u} [CommRing K] [NoZeroDivisors K] [StarRing K] [TrivialStar K]
  {z u v : Tower K (k + 1)}

/-- The dot product on the kernel has rank at most one:
`s ^ 2 (u . v) = (z . z) u_s v_s` with `s`, `u_s`, `v_s` the newest coordinates of `z`, `u`, `v`. -/
theorem sq_top_mul_dot (h2 : (2 : K) ≠ 0) (hz : re (k + 1) z = 0) (hu : InPureKernel z u)
    (hv : InPureKernel z v) :
    dot (k + 1) (mk 0 1) z ^ 2 * dot (k + 1) u v =
      dot (k + 1) z z * (dot (k + 1) (mk 0 1) u * dot (k + 1) (mk 0 1) v) := by
  have a1 := hu.top_mul_dot_self hz
  have a2 := hv.top_mul_dot_self hz
  have a3 := (hu.add hv).top_mul_dot_self hz
  have b1 := hu.top_mul_dot hz
  have b2 := hv.top_mul_dot hz
  have c3 := dot_comm (k + 1) v u
  simp only [dot_add_left, dot_add_right] at a3
  refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (2 : K) * _ = 0)).resolve_left h2)
  linear_combination dot (k + 1) (mk 0 1) z * (a3 - a1 - a2) -
    dot (k + 1) (mk 0 1) z ^ 2 * c3 + dot (k + 1) (mk 0 1) u * b2 + dot (k + 1) (mk 0 1) v * b1

omit [NoZeroDivisors K] [TrivialStar K] in
/-- The basis element of index `2 ^ k` is the newest unit. -/
theorem e_newest : e K (k + 1) (BitVec.cons true 0#k) = mk 0 1 := by
  rw [e_succ_of_msb (by simp), BitVec.setWidth_cons, e_zero]

/-- The row of the newest index in the square of the bivector matrix `u vᵀ - v uᵀ` of two kernel
vectors is zero when the newest coordinate of `z` is not. -/
theorem newest_row_sq_eq_zero (h2 : (2 : K) ≠ 0) (hz : re (k + 1) z = 0)
    (hs : dot (k + 1) (mk 0 1) z ≠ 0) (hu : InPureKernel z u) (hv : InPureKernel z v)
    {P : Matrix (BitVec (k + 1)) (BitVec (k + 1)) K}
    (hP : ∀ i j, P i j = (basis K (k + 1)).repr u i * (basis K (k + 1)).repr v j -
      (basis K (k + 1)).repr v i * (basis K (k + 1)).repr u j) (j : BitVec (k + 1)) :
    (P * P) (BitVec.cons true 0#k) j = 0 := by
  have top : ∀ x : Tower K (k + 1),
      (basis K (k + 1)).repr x (BitVec.cons true 0#k) = dot (k + 1) (mk 0 1) x := fun x => by
    rw [← dot_e_right, e_newest, dot_comm]
  have g1 := sq_top_mul_dot h2 hz hu hv
  have g2 := sq_top_mul_dot h2 hz hu hu
  have g3 := sq_top_mul_dot h2 hz hv hv
  have key : (P * P) (BitVec.cons true 0#k) j =
      dot (k + 1) (mk 0 1) u * (basis K (k + 1)).repr v j * dot (k + 1) u v -
      dot (k + 1) (mk 0 1) u * (basis K (k + 1)).repr u j * dot (k + 1) v v -
      dot (k + 1) (mk 0 1) v * (basis K (k + 1)).repr v j * dot (k + 1) u u +
      dot (k + 1) (mk 0 1) v * (basis K (k + 1)).repr u j * dot (k + 1) u v := by
    rw [Matrix.mul_apply, dot_eq_sum_repr u v, dot_eq_sum_repr v v, dot_eq_sum_repr u u,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP, hP, top, top]
    ring
  refine (mul_eq_zero.1 (?_ : dot (k + 1) (mk 0 1) z ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 hs)
  rw [key]
  linear_combination (dot (k + 1) (mk 0 1) u * (basis K (k + 1)).repr v j +
      dot (k + 1) (mk 0 1) v * (basis K (k + 1)).repr u j) * g1 -
    dot (k + 1) (mk 0 1) u * (basis K (k + 1)).repr u j * g3 -
    dot (k + 1) (mk 0 1) v * (basis K (k + 1)).repr v j * g2

end Domain

end InPureKernel

end Tower

end CayleyDickson
