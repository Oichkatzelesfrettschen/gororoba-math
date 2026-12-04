/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.ScalarMutation
public import GororobaMath.CayleyDickson.Associator

/-!
# An invariant form of the twisted left multiplications forces a scalar twist

Convention: `Tower R k` is the tower of `GororobaMath.CayleyDickson.Tower` with the product
`(p, q) (c, d) = (p c - star d q, d p + q star c)` over a commutative ring whose star is the
identity; `Tower.e R k i` is the basis unit of index `i`, the index `0#k` naming `1`; `Tower.dot k`
is the trace form and `Tower.re k` the coordinate of `1`
(`GororobaMath.CayleyDickson.AnnihilatorSymmetry`), and `x` is pure when `re k x = 0`.

For a linear map `Q` of the tower, `Tower.twMul Q x y = (x y + y x) + Q (x y - y x)` is twice the
product twisted by `Q`: the symmetric part of the product is kept and the commutator passes
through `Q`. With `Q = t • id` it is `Tower.mutMul t`, twice the scalar mutation of
`GororobaMath.CayleyDickson.ScalarMutation` (`Tower.twMul_smul_id`). The commutator is pure, so
only the values of `Q` on pure vectors enter the product.

A bilinear form `B` is invariant when twisted left multiplication by each pure basis unit is skew
for it: `B (twMul Q (e i) x) y + B x (twMul Q (e i) y) = 0` for every `i ≠ 0#k`. Over a
commutative ring without zero divisors in which `2 ≠ 0`, at every level, a nonzero symmetric
invariant form exists only when `Q` acts on the pure vectors as a scalar, for every `Q` that maps
pure vectors to pure vectors. With `u = e i` the twisted products of basis units read
`twMul Q u 1 = 2 u`, `twMul Q u u = -2`, and `twMul Q u (e j) = 2 Q (u e j)` for a pure unit
`e j ≠ u`, since distinct pure units anticommute. The proof reads the invariance at four kinds of
pairs.

1. At `(1, 1)` it gives `B u 1 = 0`, so `B 1 w = B 1 1 * re w` for every `w`.
2. At `(1, e j)` it gives `B (e i) (e j) = B 1 1` for `i = j` and `0` otherwise, the term
   `B 1 (Q (u e j))` vanishing because `Q (u e j)` is pure. So `B = B 1 1 • dot`, `B ≠ 0` gives
   `B 1 1 ≠ 0`, and the trace form is invariant.
3. At `(u, e l)` with `l ≠ i` the trace form gives `dot u (Q (u e l)) = 0`, so `Q (e m)` has no
   `e i` coordinate for `m ≠ i`: `Q` is diagonal on the pure units, `Q (e m) = q m • e m`.
4. At `(e j, e (i ^^^ j))` the skewness of left multiplication by `u` for the trace form
   (`Tower.dot_mul_left_of_star_eq_neg`) gives `q (i ^^^ j) = q j`; distinct pure indices `j` and
   `l` are joined by `i = j ^^^ l`, so `q` is constant.

Levels `0` and `1` need no separate case: there the pure vectors span at most a line, which `Q`
maps into itself, and the proof meets no pair of distinct pure units.

Two identities of left multiplication close the file. `(mulLeft (x y) - mulLeft x ∘ mulLeft y) z`
is the associator `associator x y z` at every level; `Tower.assocMap_apply` of
`GororobaMath.CayleyDickson.SingularKernel` states it at level 3. For `star u = -u`, left
multiplication by `u` and its square have the same kernel over an ordered commutative ring without
zero divisors, the reals included, since `dot (u z) (u z) = -dot z (u (u z))`.

## Main results

* `Tower.twMul_smul_id`: `twMul (t • id) = mutMul t`.
* `Tower.bilin_eq_mul_dot_of_twMul_invariant`: an invariant symmetric bilinear form is `B 1 1`
  times the trace form.
* `Tower.exists_smul_of_dot_twMul_invariant`: invariance of the trace form forces `Q v = t • v`
  for every pure `v`.
* `Tower.exists_smul_of_twMul_invariant_form`: a nonzero invariant symmetric bilinear form forces
  `Q v = t • v` for every pure `v`, at every level, over a commutative ring without zero divisors
  in which `2 ≠ 0`.
* `Tower.twMul_eq_mutMul`, `Tower.dot_twMul_add_dot_twMul`: conversely, for `Q` equal to `t` on
  the pure vectors the twisted product is `mutMul t` and the trace form is invariant, by
  `Tower.dot_mutMul_left_of_re_eq_zero`; `Tower.dot_twMul_smul_id_add` is the case `Q = t • id`.
* `Tower.exists_twMul_invariant_form_iff`: a nonzero symmetric invariant form exists exactly when
  `Q` is a scalar on the pure vectors.
* `Tower.mulLeft_mul_sub_comp_apply`:
  `(mulLeft (x y) - mulLeft x ∘ mulLeft y) z = associator x y z`.
* `Tower.ker_mulLeft_eq_ker_mulLeft_comp_self`: `ker (mulLeft u) = ker (mulLeft u ∘ mulLeft u)` for
  `star u = -u` over an ordered commutative ring without zero divisors.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

section Ring

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- Twice the product twisted by `Q`: `twMul Q x y = (x y + y x) + Q (x y - y x)`. -/
def twMul (Q : Tower R k →ₗ[R] Tower R k) (x y : Tower R k) : Tower R k :=
  x * y + y * x + Q (x * y - y * x)

omit [TrivialStar R] in
/-- The twist by `t` times the identity is twice the scalar mutation, `Tower.mutMul t`. -/
theorem twMul_smul_id (t : R) (x y : Tower R k) :
    twMul (t • LinearMap.id) x y = mutMul t x y := by
  rw [twMul, mutMul, LinearMap.smul_apply, LinearMap.id_apply]
  module

omit [TrivialStar R] in
theorem twMul_one_right (Q : Tower R k →ₗ[R] Tower R k) (x : Tower R k) :
    twMul Q x 1 = (2 : R) • x := by
  rw [twMul, mul_one, one_mul, sub_self, map_zero, add_zero, two_smul]

omit [TrivialStar R] in
theorem twMul_self (Q : Tower R k →ₗ[R] Tower R k) (x : Tower R k) :
    twMul Q x x = (2 : R) • (x * x) := by
  rw [twMul, sub_self, map_zero, add_zero, two_smul]

omit [TrivialStar R] in
/-- On an anticommuting pair the twisted product is `2 Q (x y)`. -/
theorem twMul_of_mul_comm_neg (Q : Tower R k →ₗ[R] Tower R k) {x y : Tower R k}
    (h : y * x = -(x * y)) : twMul Q x y = (2 : R) • Q (x * y) := by
  rw [twMul, h, add_neg_cancel, zero_add, sub_neg_eq_add, ← two_smul R, map_smul]

omit [TrivialStar R] in
/-- A linear map on the tower is the sum of its values on the basis units, weighted by the
coordinates. -/
theorem map_eq_sum_dot_e_smul {M : Type*} [AddCommMonoid M] [Module R M]
    (f : Tower R k →ₗ[R] M) (w : Tower R k) : f w = ∑ p, dot k w (e R k p) • f (e R k p) := by
  conv_lhs => rw [← (basis R k).sum_repr w]
  simp only [map_sum, map_smul, dot_e_right, basis_apply]

omit [TrivialStar R] in
/-- A linear map that vanishes on the basis units other than `1` vanishes on every pure
vector. -/
theorem map_eq_zero_of_re_eq_zero {M : Type*} [AddCommMonoid M] [Module R M]
    (f : Tower R k →ₗ[R] M) (hf : ∀ p, p ≠ 0#k → f (e R k p) = 0) {w : Tower R k}
    (hw : re k w = 0) : f w = 0 := by
  rw [map_eq_sum_dot_e_smul f w]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p = 0#k
  · rw [hp, e_zero, dot_one_right, hw, zero_smul]
  · rw [hf p hp, smul_zero]

omit [TrivialStar R] in
/-- Two vectors with the same coordinates are equal. -/
theorem eq_of_forall_dot_e_eq {x y : Tower R k}
    (h : ∀ p, dot k x (e R k p) = dot k y (e R k p)) : x = y :=
  (basis R k).ext_elem fun p => by rw [← dot_e_right, ← dot_e_right]; exact h p

omit [TrivialStar R] in
/-- The product of two distinct basis units is pure. -/
theorem re_e_mul_e_of_ne {i j : BitVec k} (hij : i ≠ j) : re k (e R k i * e R k j) = 0 := by
  have hx : i ^^^ j ≠ 0#k := fun h => hij (BitVec.xor_eq_zero_iff.1 h)
  rw [e_mul_e]
  split_ifs
  · rw [← dot_one_right, dot_neg_left, dot_one_right, re_e, ite_eq_right hx, neg_zero]
  · rw [re_e, ite_eq_right hx]

/-- When `Q` acts on the pure vectors as `t`, the twisted product is twice the scalar mutation:
the commutator `x y - y x` is pure. -/
theorem twMul_eq_mutMul {Q : Tower R k →ₗ[R] Tower R k} {t : R}
    (hQ : ∀ v, re k v = 0 → Q v = t • v) (x y : Tower R k) : twMul Q x y = mutMul t x y := by
  have hc : re k (x * y - y * x) = 0 := by rw [re_sub, re_mul_comm, sub_self]
  rw [twMul, hQ _ hc, mutMul]
  module

/-- Conversely to `Tower.exists_smul_of_twMul_invariant_form`: when `Q` acts on the pure vectors
as a scalar, twisted left multiplication by a pure element is skew for the trace form. -/
theorem dot_twMul_add_dot_twMul {Q : Tower R k →ₗ[R] Tower R k} {t : R}
    (hQ : ∀ v, re k v = 0 → Q v = t • v) {u : Tower R k} (hu : re k u = 0) (x y : Tower R k) :
    dot k (twMul Q u x) y + dot k x (twMul Q u y) = 0 := by
  rw [twMul_eq_mutMul hQ, twMul_eq_mutMul hQ, dot_mutMul_left_of_re_eq_zero hu, neg_add_cancel]

/-- The trace form is invariant for the twist by `t` times the identity. -/
theorem dot_twMul_smul_id_add (t : R) {u : Tower R k} (hu : re k u = 0) (x y : Tower R k) :
    dot k (twMul (t • LinearMap.id) u x) y + dot k x (twMul (t • LinearMap.id) u y) = 0 :=
  dot_twMul_add_dot_twMul (fun v _ => by rw [LinearMap.smul_apply, LinearMap.id_apply]) hu x y

/-- `(mulLeft (x y) - mulLeft x ∘ mulLeft y) z` is the associator `associator x y z`, at every
level; `Tower.assocMap_apply` of `GororobaMath.CayleyDickson.SingularKernel` is the case `k = 3`. -/
theorem mulLeft_mul_sub_comp_apply (x y z : Tower R k) :
    (mulLeft R k (x * y) - mulLeft R k x ∘ₗ mulLeft R k y) z = associator x y z :=
  rfl

end Ring

section Domain

variable {R : Type u} [CommRing R] [NoZeroDivisors R] [StarRing R] [TrivialStar R] {k : ℕ}

omit [TrivialStar R] in
/-- A symmetric bilinear form for which twisted left multiplication by every pure basis unit is
skew is `B 1 1` times the trace form, for every `Q` that maps pure vectors to pure vectors. -/
theorem bilin_eq_mul_dot_of_twMul_invariant (h2 : (2 : R) ≠ 0) (Q : Tower R k →ₗ[R] Tower R k)
    (hQ : ∀ v, re k v = 0 → re k (Q v) = 0) (B : LinearMap.BilinForm R (Tower R k))
    (hsymm : ∀ x y, B x y = B y x)
    (hinv : ∀ i : BitVec k, i ≠ 0#k → ∀ x y,
      B (twMul Q (e R k i) x) y + B x (twMul Q (e R k i) y) = 0)
    (x y : Tower R k) : B x y = B 1 1 * dot k x y := by
  have h1e : ∀ p, p ≠ 0#k → B 1 (e R k p) = 0 := fun p hp => by
    have h := hinv p hp 1 1
    rw [twMul_one_right] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [hsymm (e R k p) 1] at h
    have h' : (2 * 2 : R) * B 1 (e R k p) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero h2 h2)
  have h1 : ∀ w, re k w = 0 → B 1 w = 0 := fun w hw => map_eq_zero_of_re_eq_zero (B 1) h1e hw
  have hdiag : ∀ p, p ≠ 0#k → B (e R k p) (e R k p) = B 1 1 := fun p hp => by
    have h := hinv p hp 1 (e R k p)
    rw [twMul_one_right, twMul_self, e_mul_self k hp] at h
    simp only [map_smul, map_neg, LinearMap.smul_apply, smul_eq_mul] at h
    have h' : (2 : R) * (B (e R k p) (e R k p) - B 1 1) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left h2)
  have hoff : ∀ p q, p ≠ 0#k → q ≠ 0#k → p ≠ q → B (e R k p) (e R k q) = 0 :=
    fun p q hp hq hpq => by
      have h := hinv p hp 1 (e R k q)
      rw [twMul_one_right, twMul_of_mul_comm_neg Q (e_mul_e_anticomm k hp hq hpq)] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      rw [h1 _ (hQ _ (re_e_mul_e_of_ne hpq)), mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left h2
  let D : LinearMap.BilinForm R (Tower R k) :=
    LinearMap.mk₂ R (dot k) (dot_add_left k) (dot_smul_left k) (dot_add_right k)
      (dot_smul_right k)
  have hD : ∀ x y, D x y = dot k x y := fun _ _ => rfl
  have key : B = B 1 1 • D := LinearMap.ext_basis (basis R k) (basis R k) fun p q => by
    simp only [basis_apply, LinearMap.smul_apply, hD, dot_e_e, smul_eq_mul]
    by_cases hp : p = 0#k
    · subst hp
      by_cases hq : q = 0#k
      · subst hq
        rw [e_zero, ite_eq_left rfl, mul_one]
      · rw [e_zero, h1e q hq, ite_eq_right (Ne.symm hq), mul_zero]
    · by_cases hq : q = 0#k
      · subst hq
        rw [e_zero, hsymm (e R k p) 1, h1e p hp, ite_eq_right hp, mul_zero]
      · by_cases hpq : p = q
        · subst hpq
          rw [hdiag p hp, ite_eq_left rfl, mul_one]
        · rw [hoff p q hp hq hpq, ite_eq_right hpq, mul_zero]
  calc B x y = (B 1 1 • D) x y := LinearMap.congr_fun₂ key x y
    _ = B 1 1 * dot k x y := by rw [LinearMap.smul_apply, LinearMap.smul_apply, hD, smul_eq_mul]

/-- When the trace form is invariant for the twisted left multiplications by the pure basis
units, `Q` acts on the pure vectors as a scalar, for every `Q` that maps pure vectors to pure
vectors. -/
theorem exists_smul_of_dot_twMul_invariant (h2 : (2 : R) ≠ 0) (Q : Tower R k →ₗ[R] Tower R k)
    (hQ : ∀ v, re k v = 0 → re k (Q v) = 0)
    (hinv : ∀ i : BitVec k, i ≠ 0#k → ∀ x y,
      dot k (twMul Q (e R k i) x) y + dot k x (twMul Q (e R k i) y) = 0) :
    ∃ t : R, ∀ v, re k v = 0 → Q v = t • v := by
  have hoff : ∀ i m, i ≠ 0#k → m ≠ 0#k → i ≠ m → dot k (e R k i) (Q (e R k m)) = 0 := by
    intro i m hi hm him
    have hl : i ^^^ m ≠ 0#k := fun h => him (BitVec.xor_eq_zero_iff.1 h)
    have hli : i ≠ i ^^^ m := fun h => hm (by
      rw [← xor_xor_cancel_left i m, ← h, BitVec.xor_self])
    have h := hinv i hi (e R k i) (e R k (i ^^^ m))
    rw [twMul_self, e_mul_self k hi, twMul_of_mul_comm_neg Q (e_mul_e_anticomm k hi hl hli),
      dot_smul_left, dot_neg_left, dot_one_left, re_e, ite_eq_right hl, neg_zero, mul_zero,
      zero_add, dot_smul_right] at h
    have h3 : (2 : R) * dot k (e R k i) (Q (e R k m)) = 0 := by
      rw [e_mul_e, xor_xor_cancel_left] at h
      split_ifs at h
      · rw [map_neg, dot_neg_right] at h
        linear_combination -h
      · exact h
    exact (mul_eq_zero.1 h3).resolve_left h2
  have hdiag : ∀ m, m ≠ 0#k → Q (e R k m) = dot k (Q (e R k m)) (e R k m) • e R k m := by
    intro m hm
    refine eq_of_forall_dot_e_eq fun p => ?_
    rw [dot_smul_left, dot_e_e]
    by_cases hmp : m = p
    · subst hmp
      rw [ite_eq_left rfl, mul_one]
    · rw [ite_eq_right hmp, mul_zero]
      by_cases hp : p = 0#k
      · subst hp
        rw [e_zero, dot_one_right]
        exact hQ _ (by rw [re_e, ite_eq_right hm])
      · rw [dot_comm]
        exact hoff p m hp hm (Ne.symm hmp)
  obtain ⟨q, hq⟩ : ∃ q : BitVec k → R, ∀ m, m ≠ 0#k → Q (e R k m) = q m • e R k m :=
    ⟨fun m => dot k (Q (e R k m)) (e R k m), hdiag⟩
  have hQmul : ∀ i j, i ≠ j → Q (e R k i * e R k j) = q (i ^^^ j) • (e R k i * e R k j) := by
    intro i j hij
    have hx : i ^^^ j ≠ 0#k := fun h => hij (BitVec.xor_eq_zero_iff.1 h)
    rw [e_mul_e]
    split_ifs
    · rw [map_neg, hq _ hx, smul_neg]
    · exact hq _ hx
  have hconst : ∀ j l, j ≠ 0#k → l ≠ 0#k → j ≠ l → q j = q l := by
    intro j l hj hl hjl
    have hxl : j ^^^ l ^^^ l = j := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hxj : j ^^^ l ^^^ j = l := by
      rw [BitVec.xor_comm j l, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hi : j ^^^ l ≠ 0#k := fun h => hjl (BitVec.xor_eq_zero_iff.1 h)
    have hij : j ^^^ l ≠ j := fun h => hl (by rw [← hxj, h, BitVec.xor_self])
    have hil : j ^^^ l ≠ l := fun h => hj (by rw [← hxl, h, BitVec.xor_self])
    have h := hinv _ hi (e R k j) (e R k l)
    rw [twMul_of_mul_comm_neg Q (e_mul_e_anticomm k hi hj hij),
      twMul_of_mul_comm_neg Q (e_mul_e_anticomm k hi hl hil), hQmul _ _ hij, hQmul _ _ hil, hxj,
      hxl, dot_smul_left, dot_smul_left, dot_smul_right, dot_smul_right] at h
    have hstar : star (e R k (j ^^^ l)) = -e R k (j ^^^ l) := by rw [star_e, ite_eq_right hi]
    have hs := dot_mul_left_of_star_eq_neg hstar (e R k j) (e R k l)
    have hsv : dot k (e R k (j ^^^ l) * e R k j) (e R k l) = 1 ∨
        dot k (e R k (j ^^^ l) * e R k j) (e R k l) = -1 := by
      rw [e_mul_e, hxj]
      split_ifs
      · right
        rw [dot_neg_left, dot_e_e, ite_eq_left rfl]
      · left
        rw [dot_e_e, ite_eq_left rfl]
    have h' : (2 : R) * (q j - q l) * dot k (e R k (j ^^^ l) * e R k j) (e R k l) = 0 := by
      linear_combination -h + 2 * q j * hs
    have h'' : (2 : R) * (q j - q l) = 0 := by
      rcases hsv with hs1 | hs1
      · rw [hs1] at h'
        linear_combination h'
      · rw [hs1] at h'
        linear_combination -h'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h'').resolve_left h2)
  by_cases hex : ∃ p : BitVec k, p ≠ 0#k
  · obtain ⟨p, hp⟩ := hex
    refine ⟨q p, fun v hv => ?_⟩
    have h0 := map_eq_zero_of_re_eq_zero (Q - q p • LinearMap.id) (fun m hm => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hq m hm]
      by_cases hmp : m = p
      · rw [hmp, sub_self]
      · rw [hconst m p hm hp hmp, sub_self]) hv
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h0
    exact h0
  · refine ⟨0, fun v hv => ?_⟩
    rw [zero_smul]
    exact map_eq_zero_of_re_eq_zero Q (fun m hm => absurd ⟨m, hm⟩ hex) hv

/-- A nonzero symmetric bilinear form for which twisted left multiplication by every pure basis
unit is skew forces the twist to be a scalar on the pure vectors: for every `Q` that maps pure
vectors to pure vectors there is `t` with `Q v = t • v` for every pure `v`. It holds at every
level over every commutative ring without zero divisors in which `2 ≠ 0`. -/
theorem exists_smul_of_twMul_invariant_form (h2 : (2 : R) ≠ 0) (Q : Tower R k →ₗ[R] Tower R k)
    (hQ : ∀ v, re k v = 0 → re k (Q v) = 0) (B : LinearMap.BilinForm R (Tower R k))
    (hsymm : ∀ x y, B x y = B y x)
    (hinv : ∀ i : BitVec k, i ≠ 0#k → ∀ x y,
      B (twMul Q (e R k i) x) y + B x (twMul Q (e R k i) y) = 0)
    (hB : B ≠ 0) : ∃ t : R, ∀ v, re k v = 0 → Q v = t • v := by
  have hBd := bilin_eq_mul_dot_of_twMul_invariant h2 Q hQ B hsymm hinv
  have ha : B 1 1 ≠ 0 := fun ha => hB (LinearMap.ext₂ fun x y => by
    rw [hBd x y, ha, zero_mul, LinearMap.zero_apply, LinearMap.zero_apply])
  refine exists_smul_of_dot_twMul_invariant h2 Q hQ fun i hi x y => ?_
  have h := hinv i hi x y
  rw [hBd (twMul Q (e R k i) x) y, hBd x (twMul Q (e R k i) y), ← mul_add] at h
  exact (mul_eq_zero.1 h).resolve_left ha

/-- For `Q` mapping pure vectors to pure vectors, a nonzero symmetric bilinear form for which
twisted left multiplication by every pure basis unit is skew exists exactly when `Q` is a scalar
on the pure vectors; the trace form is one. -/
theorem exists_twMul_invariant_form_iff (h2 : (2 : R) ≠ 0) (Q : Tower R k →ₗ[R] Tower R k)
    (hQ : ∀ v, re k v = 0 → re k (Q v) = 0) :
    (∃ B : LinearMap.BilinForm R (Tower R k), B ≠ 0 ∧ (∀ x y, B x y = B y x) ∧
      ∀ i : BitVec k, i ≠ 0#k → ∀ x y,
        B (twMul Q (e R k i) x) y + B x (twMul Q (e R k i) y) = 0) ↔
      ∃ t : R, ∀ v, re k v = 0 → Q v = t • v := by
  constructor
  · rintro ⟨B, hB, hsymm, hinv⟩
    exact exists_smul_of_twMul_invariant_form h2 Q hQ B hsymm hinv hB
  · rintro ⟨t, ht⟩
    let D : LinearMap.BilinForm R (Tower R k) :=
      LinearMap.mk₂ R (dot k) (dot_add_left k) (dot_smul_left k) (dot_add_right k)
        (dot_smul_right k)
    have hD : ∀ x y, D x y = dot k x y := fun _ _ => rfl
    refine ⟨D, fun h => ?_, fun x y => by rw [hD, hD, dot_comm], fun i hi x y => ?_⟩
    · have h1 := LinearMap.congr_fun₂ h 1 1
      rw [hD, dot_one_right, re_one, LinearMap.zero_apply, LinearMap.zero_apply] at h1
      exact h2 (by rw [← one_add_one_eq_two, h1, add_zero])
    · rw [hD, hD]
      exact dot_twMul_add_dot_twMul ht (by rw [re_e, ite_eq_right hi]) x y

end Domain

section Ordered

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] [PartialOrder R]
  [IsOrderedAddMonoid R] [NoZeroDivisors R] {k : ℕ}

/-- For `star u = -u`, left multiplication by `u` and its square have the same kernel over an
ordered commutative ring without zero divisors: `u (u z) = 0` gives
`dot (u z) (u z) = -dot z (u (u z)) = 0`. -/
theorem ker_mulLeft_eq_ker_mulLeft_comp_self (hsq : ∀ x : R, 0 ≤ x * x) {u : Tower R k}
    (hu : star u = -u) :
    LinearMap.ker (mulLeft R k u) = LinearMap.ker (mulLeft R k u ∘ₗ mulLeft R k u) := by
  ext z
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, mulLeft_apply]
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    apply eq_zero_of_dot_self_eq_zero hsq
    rw [dot_mul_left_of_star_eq_neg hu z (u * z), h, dot_zero_right, neg_zero]

end Ordered

/-- The real instance: for `star u = -u` in `Tower ℝ k`,
`ker (mulLeft u) = ker (mulLeft u ∘ mulLeft u)`. -/
example {k : ℕ} {u : Tower ℝ k} (hu : star u = -u) :
    LinearMap.ker (mulLeft ℝ k u) = LinearMap.ker (mulLeft ℝ k u ∘ₗ mulLeft ℝ k u) :=
  ker_mulLeft_eq_ker_mulLeft_comp_self (fun a => mul_self_nonneg a) hu

end Tower

end CayleyDickson
