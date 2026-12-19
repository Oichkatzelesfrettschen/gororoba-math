/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Kaplansky
public import GororobaMath.CayleyDickson.OrderThree
public import GororobaMath.CayleyDickson.PureDoublingTransport
public import GororobaMath.CayleyDickson.TowerModule

/-!
# Left multiplication by the newest-unit lift of an element with pure halves

Convention: the product of `Tower R (k + 1)` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`, over a
commutative ring whose star is the identity; `Tower.dot k` is the trace form and `Tower.re k` the
coordinate of `1`. The newest unit is `i = mk 0 1`, and an element is pure when its coordinate
of `1` is zero.

For `x = mk a b` with pure halves, `i x = mk b (-a)`, and left multiplication satisfies

    L_(i x) + L_i L_x = 2 ((i x) 1ᵀ + x iᵀ - 1 (i x)ᵀ - i xᵀ),

the operator identity of row A5-757 of the findings ledger of gororoba-quantum
(`docs/evidence/cd-lift-frames/README.md`, "Input identities"). Each half of the left side is a sum
of two anticommutators with a pure factor, and the polarization
`Tower.mul_add_mul_of_re_eq_zero` of `GororobaMath.CayleyDickson.PureDoublingTransport` reduces
each to multiples of that factor and of `1`. `Tower.newest_mul_mk` states over every such ring
the product that `Tower.iota_mul_mk_of_star_eq_neg` of `AnnihilatorBound` states over a field.
The proof uses no associativity or alternativity, so the identity holds at every level and over
every such ring.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The trace form against a conjugate: `⟨u, star v⟩ = -⟨u, v⟩` for pure `u`. -/
theorem dot_star_right_of_re_eq_zero {u : Tower R k} (hu : re k u = 0) (v : Tower R k) :
    dot k u (star v) = -dot k u v := by
  rw [star_eq_smul_one_sub, dot_sub_right, dot_smul_right, dot_one_right, hu, mul_zero, zero_sub]

/-- The newest unit carries `mk a b` with pure halves to `mk b (-a)`. -/
theorem newest_mul_mk {a b : Tower R k} (ha : re k a = 0) (hb : re k b = 0) :
    mk (0 : Tower R k) 1 * mk a b = mk b (-a) := by
  rw [mk_mul_mk, star_eq_neg_of_re_eq_zero ha, star_eq_neg_of_re_eq_zero hb, zero_mul, mul_one,
    one_mul, zero_sub, neg_neg, mul_zero, zero_add]

/-- The operator identity of the newest-unit lift, applied to `y = mk c e`:
`(i x) y + i (x y) = 2 (re y • i x + ⟨i, y⟩ • x - ⟨i x, y⟩ • 1 - ⟨x, y⟩ • i)`. -/
theorem newest_lift_operator {a b : Tower R k} (ha : re k a = 0) (hb : re k b = 0)
    (c e : Tower R k) :
    (mk (0 : Tower R k) 1 * mk a b) * mk c e + mk (0 : Tower R k) 1 * (mk a b * mk c e) =
      (2 : R) • (re (k + 1) (mk c e) • (mk (0 : Tower R k) 1 * mk a b) +
        dot (k + 1) (mk (0 : Tower R k) 1) (mk c e) • mk a b -
        dot (k + 1) (mk (0 : Tower R k) 1 * mk a b) (mk c e) • (1 : Tower R (k + 1)) -
        dot (k + 1) (mk a b) (mk c e) • mk (0 : Tower R k) 1) := by
  have sa := star_eq_neg_of_re_eq_zero ha
  have sb := star_eq_neg_of_re_eq_zero hb
  have p1 := mul_add_mul_of_re_eq_zero hb c
  have p2 := mul_add_mul_of_re_eq_zero ha (star e)
  have p3 := mul_add_mul_of_re_eq_zero hb e
  have p4 := mul_add_mul_of_re_eq_zero ha (star c)
  rw [re_star, dot_star_right_of_re_eq_zero ha] at p2 p4
  rw [newest_mul_mk ha hb, mk_mul_mk, mk_mul_mk, mk_mul_mk, re_mk, dot_mk, dot_mk, dot_mk,
    dot_zero_left, zero_add, dot_comm k 1 e, dot_one_right, one_eq_mk]
  simp only [sub_eq_add_neg, neg_mk, smul_mk, add_mk, mk_inj, star_add, star_neg, star_mul,
    star_star, sa, sb, zero_mul, mul_zero, one_mul, mul_one, zero_add, smul_zero, neg_zero,
    add_zero, dot_neg_left, mul_neg, neg_mul, neg_neg]
  constructor
  · linear_combination (norm := module) p1 + p2
  · linear_combination (norm := module) p3 - p4

end CayleyDickson.Tower
