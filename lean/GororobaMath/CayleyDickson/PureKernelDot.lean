/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Kaplansky
public import GororobaMath.CayleyDickson.LeftMulMatrix
public import GororobaMath.CayleyDickson.TraceForm

/-!
# The dot product on the kernel of the pure part of left multiplication

Convention: the product of `Tower R k` is `(a, b) (c, d) = (a c - star d b, d a + b star c)`
over a commutative ring whose star is the identity, `Tower.dot` is the bilinear sum of the
products of corresponding coordinates, and `mk 0 1` is the newest unit of level `k + 1`, the
basis element of index `2 ^ k`. The coordinate of `v` there is `dot (k + 1) (mk 0 1) v`.

For a pure `z` the matrix `C_z` of gororoba-quantum is the pure part of left multiplication by
`z` on pure elements. A pure `v` lies in its kernel exactly when `z * v` is a multiple of `1`,
the predicate `Tower.InPureKernel z v`.

## Main results

* `Tower.InPureKernel.top_mul_dot_self`, `Tower.InPureKernel.top_mul_dot`: let `s` be the newest
  coordinate of `z`. A kernel vector `v` whose newest coordinate is zero has `s (v . v) = 0` and
  `s (z . v) = 0`, at every level and over every commutative ring.
* `Tower.InPureKernel.sq_top_mul_dot`: over a field with `2 ≠ 0` and for `s ≠ 0`, any two kernel
  vectors satisfy `s ^ 2 (u . v) = (z . z) u_s v_s` with `u_s`, `v_s` their newest coordinates.
* `Tower.InPureKernel.newest_row_sq_eq_zero`: under the same hypotheses the row of the newest
  index in the square of the bivector matrix `P = u vᵀ - v uᵀ` is zero.

The hypothesis `s ≠ 0` stands in place of any condition on the rank of `C_z`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The pure element `v` lies in the kernel of the pure part of left multiplication by `z`: the
product `z * v` is a multiple of `1`. -/
def InPureKernel (z v : Tower R k) : Prop :=
  re k v = 0 ∧ ∃ r : R, z * v = r • (1 : Tower R k)

/-- The two halves of the kernel equation for a pure `z` and a pure `v` whose newest coordinate is
zero. -/
theorem halves_of_mk_mul_mk_eq_smul_one {x y a b : Tower R k} {r : R} (ha : re k a = 0)
    (hb : re k b = 0) (h : mk x y * mk a b = r • (1 : Tower R (k + 1))) :
    x * a + b * y = r • (1 : Tower R k) ∧ b * x - y * a = 0 := by
  rw [mk_mul_mk, one_eq_mk, smul_mk, smul_zero, mk_inj, star_eq_neg_of_re_eq_zero ha,
    star_eq_neg_of_re_eq_zero hb, neg_mul, sub_neg_eq_add, mul_neg, ← sub_eq_add_neg] at h
  exact h

/-- For pure `x`, `a`, `b` the trilinear form `(x a) . b` is cyclic. -/
theorem dot_mul_cyclic {x a b : Tower R k} (ha : re k a = 0) (hb : re k b = 0) :
    dot k (x * a) b = dot k (b * x) a := by
  rw [(dot_mul_adjoint k x a b).2, (dot_mul_adjoint k b x a).1, star_eq_neg_of_re_eq_zero ha,
    star_eq_neg_of_re_eq_zero hb, mul_neg, neg_mul, dot_neg_right]

omit [TrivialStar R] in
theorem dot_newest_mk (a b : Tower R k) : dot (k + 1) (mk 0 1) (mk a b) = re k b := by
  rw [dot_mk, dot_zero_left, zero_add, dot_comm, dot_one_right]

namespace InPureKernel

variable {z v w : Tower R (k + 1)}

/-- A kernel vector with newest coordinate zero is isotropic up to the newest coordinate of `z`. -/
theorem top_mul_dot_self (hv : InPureKernel z v) (h0 : dot (k + 1) (mk 0 1) v = 0) :
    dot (k + 1) (mk 0 1) z * dot (k + 1) v v = 0 := by
  obtain ⟨x, y⟩ := z
  obtain ⟨a, b⟩ := v
  obtain ⟨ha, r, h⟩ := hv
  change dot (k + 1) (mk 0 1) (mk a b) = 0 at h0
  rw [dot_newest_mk] at h0
  obtain ⟨h1, h2⟩ := halves_of_mk_mul_mk_eq_smul_one (x := x) (y := y) ha h0 h
  have e1 := congrArg (fun t => dot k t b) h1
  have e2 := congrArg (fun t => dot k t a) h2
  simp only [dot_add_left, dot_sub_left, dot_smul_left, dot_zero_left] at e1 e2
  rw [dot_mul_self_left, dot_comm k 1 b, dot_one_right, h0] at e1
  rw [dot_mul_self_right] at e2
  have e3 := dot_mul_cyclic (x := x) ha h0
  change dot (k + 1) (mk 0 1) (mk x y) * dot (k + 1) (mk a b) (mk a b) = 0
  rw [dot_newest_mk, dot_mk]
  linear_combination e1 - e2 - e3

/-- A kernel vector with newest coordinate zero is orthogonal to `z` up to the newest coordinate of
`z`. -/
theorem top_mul_dot (hv : InPureKernel z v) (h0 : dot (k + 1) (mk 0 1) v = 0) :
    dot (k + 1) (mk 0 1) z * dot (k + 1) z v = 0 := by
  obtain ⟨x, y⟩ := z
  obtain ⟨a, b⟩ := v
  obtain ⟨ha, r, h⟩ := hv
  change re k a = 0 at ha
  change dot (k + 1) (mk 0 1) (mk a b) = 0 at h0
  rw [dot_newest_mk] at h0
  obtain ⟨h1, h2⟩ := halves_of_mk_mul_mk_eq_smul_one (x := x) (y := y) ha h0 h
  have e0 := congrArg (fun t => dot k t 1) h1
  have e1 := congrArg (fun t => dot k t y) h1
  have e2 := congrArg (fun t => dot k t x) h2
  simp only [dot_add_left, dot_sub_left, dot_smul_left, dot_zero_left] at e0 e1 e2
  rw [(dot_mul_adjoint k x a 1).2, (dot_mul_adjoint k b y 1).1, star_eq_neg_of_re_eq_zero ha,
    star_eq_neg_of_re_eq_zero h0, one_mul, mul_one, dot_neg_right, dot_neg_right,
    dot_one_right, re_one, mul_one] at e0
  rw [dot_mul_self_right, h0, dot_comm k 1 y, dot_one_right, (dot_mul_adjoint k x a y).2,
    star_eq_neg_of_re_eq_zero ha, mul_neg, dot_neg_right, dot_comm k x (y * a)] at e1
  rw [dot_mul_self_right, h0] at e2
  change dot (k + 1) (mk 0 1) (mk x y) * dot (k + 1) (mk x y) (mk a b) = 0
  rw [dot_newest_mk, dot_mk]
  linear_combination -re k y * e0 + e1 - e2

omit [TrivialStar R] in
theorem add (hv : InPureKernel z v) (hw : InPureKernel z w) : InPureKernel z (v + w) := by
  obtain ⟨hv, r, hr⟩ := hv
  obtain ⟨hw, t, ht⟩ := hw
  exact ⟨by rw [re_add, hv, hw, add_zero], r + t, by rw [mul_add, hr, ht, add_smul]⟩

theorem smul (c : R) (hv : InPureKernel z v) : InPureKernel z (c • v) := by
  obtain ⟨hv, r, hr⟩ := hv
  refine ⟨?_, c * r, ?_⟩
  · rw [← dot_one_right, dot_smul_left, dot_one_right, hv, mul_zero]
  · rw [mul_smul_comm', hr, smul_smul]

/-- A pure element lies in its own kernel: `z * z = -(z . z)`. -/
theorem self (hz : re (k + 1) z = 0) : InPureKernel z z := by
  refine ⟨hz, -dot (k + 1) z z, ?_⟩
  have h := (mul_star_eq_dot (k + 1) z).1
  rw [star_eq_neg_of_re_eq_zero hz, mul_neg] at h
  rw [neg_smul, ← h, neg_neg]

section Field

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {z u v : Tower K (k + 1)}

/-- The dot product on the kernel has rank at most one:
`s ^ 2 (u . v) = (z . z) u_s v_s` with `s`, `u_s`, `v_s` the newest coordinates of `z`, `u`, `v`. -/
theorem sq_top_mul_dot (h2 : (2 : K) ≠ 0) (hz : re (k + 1) z = 0)
    (hs : dot (k + 1) (mk 0 1) z ≠ 0) (hu : InPureKernel z u) (hv : InPureKernel z v) :
    dot (k + 1) (mk 0 1) z ^ 2 * dot (k + 1) u v =
      dot (k + 1) z z * (dot (k + 1) (mk 0 1) u * dot (k + 1) (mk 0 1) v) := by
  set s := dot (k + 1) (mk 0 1) z with hsdef
  set p := dot (k + 1) (mk 0 1) u with hp
  set q := dot (k + 1) (mk 0 1) v with hq
  have ku : InPureKernel z (s • u + (-p) • z) := (hu.smul s).add ((self hz).smul (-p))
  have kv : InPureKernel z (s • v + (-q) • z) := (hv.smul s).add ((self hz).smul (-q))
  have tu : dot (k + 1) (mk 0 1) (s • u + (-p) • z) = 0 := by
    rw [dot_add_right, dot_smul_right, dot_smul_right, ← hsdef, ← hp]; ring
  have tv : dot (k + 1) (mk 0 1) (s • v + (-q) • z) = 0 := by
    rw [dot_add_right, dot_smul_right, dot_smul_right, ← hsdef, ← hq]; ring
  have tw : dot (k + 1) (mk 0 1) ((s • u + (-p) • z) + (s • v + (-q) • z)) = 0 := by
    rw [dot_add_right, tu, tv, add_zero]
  have a1 := (mul_eq_zero.1 (ku.top_mul_dot_self tu)).resolve_left hs
  have a2 := (mul_eq_zero.1 (kv.top_mul_dot_self tv)).resolve_left hs
  have a3 := (mul_eq_zero.1 ((ku.add kv).top_mul_dot_self tw)).resolve_left hs
  have b1 := (mul_eq_zero.1 (ku.top_mul_dot tu)).resolve_left hs
  have b2 := (mul_eq_zero.1 (kv.top_mul_dot tv)).resolve_left hs
  have c1 := dot_comm (k + 1) u z
  have c2 := dot_comm (k + 1) v z
  have c3 := dot_comm (k + 1) v u
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right] at a1 a2 a3 b1 b2
  refine mul_left_cancel₀ h2 ?_
  linear_combination a3 - a1 - a2 + 2 * q * b1 + 2 * p * b2 - s ^ 2 * c3 + s * q * c1 +
    s * p * c2

omit [TrivialStar K] in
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
  have g1 := sq_top_mul_dot h2 hz hs hu hv
  have g2 := sq_top_mul_dot h2 hz hs hu hu
  have g3 := sq_top_mul_dot h2 hz hs hv hv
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

end Field

end InPureKernel

end Tower

end CayleyDickson
