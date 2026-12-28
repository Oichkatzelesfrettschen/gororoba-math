/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Associator
public import GororobaMath.CayleyDickson.Kaplansky

/-!
# The Cayley-Dickson tower with doubling parameters

Convention: over a commutative ring `R` whose star is the identity and for a sequence
`γ : ℕ → R`, the product of `ParamTower γ (k + 1)` is

  `(a, b) (c, d) = (a c + γ k • (star d b), d a + b star c)`,

with `star (a, b) = (star a, -b)` and the unit `(1, 0)`. The index of `γ` is the level of the two
factors: `γ 0` acts on pairs of coefficients, and the outermost double of level `n` takes
`γ (n - 1)`. The product is `cd_multiply_split` of gororoba-open
(`crates/cd_kernel/src/cayley_dickson/signature.rs`) with `gammas[k]` read as `γ k`, and `mul` of
the functor `SplitTower` in `rocq/quantum/SplitDoublingTower.v`; the parameter vector
`(g_1, ..., g_n)` of gororoba-quantum's findings row A5-763 is `(γ 0, ..., γ (n - 1))`.

`ParamTower γ k` has the carrier of `Tower R k`, and its sum, unit, star, scalar action, coordinate
of `1` and basis are those of `Tower R k`: a parameter enters the product alone. At `γ = -1` the
product is the one of `Tower R k` too.

The norm is the diagonal form `∑ p, weight γ k p * x_p ^ 2`, where `weight γ k p` is the product of
`-γ i` over the set bits `i` of `p`: the form `⟨1, -γ 0⟩ ⊗ ... ⊗ ⟨1, -γ (k - 1)⟩`.

## Main results

* `ParamTower.instNonAssocRing`, `ParamTower.instStarRing`, `ParamTower.instModule`: every level is
  a nonassociative star ring and an `R`-module whose scalars pass through both factors.
* `ParamTower.unit_mul_unit`: the outermost imaginary unit of level `k + 1` squares to `γ k`.
* `ParamTower.mulAux_eq_mul`, `ParamTower.equivTower`: if `γ i = -1` for every `i < k`, the
  identity map is a star ring isomorphism onto `Tower R k`.
* `ParamTower.e_mul_e`: `e p * e q = (sign p q * weight (p &&& q)) • e (p ^^^ q)`, with the sign of
  the standard tower.
* `ParamTower.form_eq_re_mul_star`, `ParamTower.form_eq_sum_repr`: the trace form `re (x * star y)`
  in coordinates.
* `ParamTower.mul_star_eq_normSq`: `x * star x = star x * x = N(x) • 1`, with `N(x) = normSq x`.
* `ParamTower.mul_self_eq_smul_sub`: `x * x = (2 re x) • x - N(x) • 1`.
-/

@[expose] public section

namespace CayleyDickson

universe u

/-- The `k`-fold Cayley-Dickson double of `R` with doubling parameters `γ 0, ..., γ (k - 1)`, the
outermost double taking `γ (k - 1)`. The carrier is that of `Tower R k`. -/
def ParamTower {R : Type u} (_γ : ℕ → R) (k : ℕ) : Type u := Tower R k

namespace ParamTower

variable {R : Type u} [CommRing R] [StarRing R]

/-- The product of `ParamTower γ k` on the carrier `Tower R k`: `cd_multiply_split` of gororoba-open
and `mul` of the functor `SplitTower` in `rocq/quantum/SplitDoublingTower.v`. -/
def mulAux (γ : ℕ → R) : (k : ℕ) → Tower R k → Tower R k → Tower R k
  | 0, x, y => (show R from x) * (show R from y)
  | k + 1, ⟨a, b⟩, ⟨c, d⟩ =>
    Tower.mk (mulAux γ k a c + γ k • mulAux γ k (star d) b)
      (mulAux γ k d a + mulAux γ k b (star c))

theorem mulAux_mk (γ : ℕ → R) {k : ℕ} (a b c d : Tower R k) :
    mulAux γ (k + 1) (Tower.mk a b) (Tower.mk c d) =
      Tower.mk (mulAux γ k a c + γ k • mulAux γ k (star d) b)
        (mulAux γ k d a + mulAux γ k b (star c)) := rfl

theorem mulAux_add (γ : ℕ → R) : ∀ (k : ℕ) (x y z : Tower R k),
    mulAux γ k x (y + z) = mulAux γ k x y + mulAux γ k x z ∧
      mulAux γ k (x + y) z = mulAux γ k x z + mulAux γ k y z
  | 0, x, y, z =>
    ⟨mul_add (show R from x) (show R from y) (show R from z),
      add_mul (show R from x) (show R from y) (show R from z)⟩
  | k + 1, ⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩ => by
    have hl := fun x y z => (mulAux_add γ k x y z).1
    have hr := fun x y z => (mulAux_add γ k x y z).2
    change mulAux γ (k + 1) (Tower.mk a b) (Tower.mk c d + Tower.mk e f) =
        mulAux γ (k + 1) (Tower.mk a b) (Tower.mk c d) +
          mulAux γ (k + 1) (Tower.mk a b) (Tower.mk e f) ∧
      mulAux γ (k + 1) (Tower.mk a b + Tower.mk c d) (Tower.mk e f) =
        mulAux γ (k + 1) (Tower.mk a b) (Tower.mk e f) +
          mulAux γ (k + 1) (Tower.mk c d) (Tower.mk e f)
    simp only [Tower.add_mk, mulAux_mk, star_add, hl, hr, smul_add, Tower.mk_inj]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> abel

theorem mulAux_smul [TrivialStar R] (γ : ℕ → R) : ∀ (k : ℕ) (r : R) (x y : Tower R k),
    mulAux γ k x (r • y) = r • mulAux γ k x y ∧ mulAux γ k (r • x) y = r • mulAux γ k x y
  | 0, r, x, y =>
    ⟨mul_left_comm (show R from x) r (show R from y),
      mul_assoc r (show R from x) (show R from y)⟩
  | k + 1, r, ⟨a, b⟩, ⟨c, d⟩ => by
    have hl := fun x y => (mulAux_smul γ k r x y).1
    have hr := fun x y => (mulAux_smul γ k r x y).2
    change mulAux γ (k + 1) (Tower.mk a b) (r • Tower.mk c d) =
        r • mulAux γ (k + 1) (Tower.mk a b) (Tower.mk c d) ∧
      mulAux γ (k + 1) (r • Tower.mk a b) (Tower.mk c d) =
        r • mulAux γ (k + 1) (Tower.mk a b) (Tower.mk c d)
    simp only [Tower.smul_mk, mulAux_mk, Tower.star_smul', hl, hr, smul_add,
      smul_comm (γ k) r, and_self]

theorem mulAux_one (γ : ℕ → R) : ∀ (k : ℕ) (x : Tower R k),
    mulAux γ k x 1 = x ∧ mulAux γ k 1 x = x ∧ mulAux γ k x 0 = 0 ∧ mulAux γ k 0 x = 0
  | 0, x => ⟨mul_one (show R from x), one_mul (show R from x), mul_zero (show R from x),
      zero_mul (show R from x)⟩
  | k + 1, ⟨a, b⟩ => by
    have h1 := fun x => (mulAux_one γ k x).1
    have h2 := fun x => (mulAux_one γ k x).2.1
    have h3 := fun x => (mulAux_one γ k x).2.2.1
    have h4 := fun x => (mulAux_one γ k x).2.2.2
    change mulAux γ (k + 1) (Tower.mk a b) (Tower.mk 1 0) = Tower.mk a b ∧
      mulAux γ (k + 1) (Tower.mk 1 0) (Tower.mk a b) = Tower.mk a b ∧
      mulAux γ (k + 1) (Tower.mk a b) (Tower.mk 0 0) = Tower.mk 0 0 ∧
      mulAux γ (k + 1) (Tower.mk 0 0) (Tower.mk a b) = Tower.mk 0 0
    simp only [mulAux_mk, star_one, star_zero, h1, h2, h3, h4, smul_zero, add_zero, zero_add,
      and_self]

theorem star_mulAux [TrivialStar R] (γ : ℕ → R) : ∀ (k : ℕ) (x y : Tower R k),
    star (mulAux γ k x y) = mulAux γ k (star y) (star x)
  | 0, x, y => star_mul (show R from x) (show R from y)
  | k + 1, ⟨a, b⟩, ⟨c, d⟩ => by
    have hneg : ∀ x y : Tower R k, mulAux γ k (-x) y = -mulAux γ k x y ∧
        mulAux γ k x (-y) = -mulAux γ k x y := fun x y => by
      rw [← neg_one_smul R x, ← neg_one_smul R y, (mulAux_smul γ k _ _ _).1,
        (mulAux_smul γ k _ _ _).2, neg_one_smul]
      exact ⟨rfl, rfl⟩
    change star (mulAux γ (k + 1) (Tower.mk a b) (Tower.mk c d)) =
      mulAux γ (k + 1) (star (Tower.mk c d)) (star (Tower.mk a b))
    simp only [mulAux_mk, Tower.star_mk, star_add, Tower.star_smul', star_mulAux γ k, star_star,
      star_neg, (hneg _ _).1, (hneg _ _).2, neg_neg, neg_add]
    rw [add_comm (-mulAux γ k d a)]

variable {γ : ℕ → R} {k : ℕ}

instance instAddCommGroup : AddCommGroup (ParamTower γ k) :=
  inferInstanceAs (AddCommGroup (Tower R k))

/-- Every level is a nonassociative ring under the product with parameters. -/
instance instNonAssocRing : NonAssocRing (ParamTower γ k) where
  mul := mulAux γ k
  one := (1 : Tower R k)
  left_distrib x y z := (mulAux_add γ k x y z).1
  right_distrib x y z := (mulAux_add γ k x y z).2
  zero_mul x := (mulAux_one γ k x).2.2.2
  mul_zero x := (mulAux_one γ k x).2.2.1
  one_mul x := (mulAux_one γ k x).2.1
  mul_one x := (mulAux_one γ k x).1

/-- Conjugation is that of `Tower R k`, and it reverses the product with parameters. -/
instance instStarRing [TrivialStar R] : StarRing (ParamTower γ k) where
  star := (star : Tower R k → Tower R k)
  star_involutive := star_star (R := Tower R k)
  star_mul := star_mulAux γ k
  star_add := star_add (R := Tower R k)

instance instModule : Module R (ParamTower γ k) := inferInstanceAs (Module R (Tower R k))

/-- The element `(a, b)` of level `k + 1`. -/
def mk (a b : ParamTower γ k) : ParamTower γ (k + 1) := Tower.mk (R := R) (k := k) a b

theorem mk_mul_mk [TrivialStar R] (a b c d : ParamTower γ k) :
    mk a b * mk c d = mk (a * c + γ k • (star d * b)) (d * a + b * star c) := rfl

theorem star_mk [TrivialStar R] (a b : ParamTower γ k) : star (mk a b) = mk (star a) (-b) := rfl

theorem add_mk (a b c d : ParamTower γ k) : mk a b + mk c d = mk (a + c) (b + d) := rfl

theorem neg_mk (a b : ParamTower γ k) : -mk a b = mk (-a) (-b) := rfl

theorem smul_mk (r : R) (a b : ParamTower γ k) : r • mk a b = mk (r • a) (r • b) := rfl

theorem one_eq_mk : (1 : ParamTower γ (k + 1)) = mk 1 0 := rfl

theorem zero_eq_mk : (0 : ParamTower γ (k + 1)) = mk 0 0 := rfl

omit [CommRing R] [StarRing R] in
theorem mk_inj {R : Type u} {γ : ℕ → R} {a b c d : ParamTower γ k} :
    mk a b = mk c d ↔ a = c ∧ b = d := CayleyDickson.ext_iff

omit [CommRing R] [StarRing R] in
theorem exists_mk {R : Type u} {γ : ℕ → R} (x : ParamTower γ (k + 1)) :
    ∃ a b : ParamTower γ k, x = mk a b :=
  match x with
  | ⟨a, b⟩ => ⟨a, b, rfl⟩

/-- Scalars pass through the right factor. -/
instance instSMulCommClass [TrivialStar R] : SMulCommClass R (ParamTower γ k) (ParamTower γ k) :=
  ⟨fun r x y => (mulAux_smul γ k r x y).1.symm⟩

/-- Scalars pass through the left factor. -/
instance instIsScalarTower [TrivialStar R] : IsScalarTower R (ParamTower γ k) (ParamTower γ k) :=
  ⟨fun r x y => (mulAux_smul γ k r x y).2⟩

theorem star_smul' [TrivialStar R] (r : R) (x : ParamTower γ k) : star (r • x) = r • star x :=
  Tower.star_smul' (k := k) r x

/-- The outermost imaginary unit of level `k + 1` squares to the parameter `γ k`. -/
theorem unit_mul_unit [TrivialStar R] :
    (mk 0 1 : ParamTower γ (k + 1)) * mk 0 1 = γ k • (1 : ParamTower γ (k + 1)) := by
  rw [mk_mul_mk, star_one, star_zero, mul_zero, mul_zero, zero_add, mul_one, add_zero,
    one_eq_mk, smul_mk, smul_zero]

/-! ### The parameter vector `-1` -/

/-- With `γ i = -1` below level `k` the product is that of `Tower R k`. -/
theorem mulAux_eq_mul {γ : ℕ → R} : ∀ {k : ℕ} (_ : ∀ i < k, γ i = -1) (x y : Tower R k),
    mulAux γ k x y = x * y
  | 0, _, _, _ => rfl
  | k + 1, h, ⟨a, b⟩, ⟨c, d⟩ => by
    have ih := fun x y => mulAux_eq_mul (fun i hi => h i (Nat.lt_succ_of_lt hi)) (k := k) x y
    change mulAux γ (k + 1) (Tower.mk a b) (Tower.mk c d) = Tower.mk a b * Tower.mk c d
    rw [mulAux_mk, Tower.mk_mul_mk, h k (Nat.lt_succ_self k), neg_one_smul, ← sub_eq_add_neg,
      ih, ih, ih, ih]

/-- With `γ i = -1` below level `k` the identity map is a star ring isomorphism onto the standard
tower `Tower R k`. -/
def equivTower [TrivialStar R] (h : ∀ i < k, γ i = -1) : ParamTower γ k ≃⋆+* Tower R k where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := mulAux_eq_mul h
  map_add' _ _ := rfl
  map_star' _ := rfl

theorem equivTower_smul [TrivialStar R] (h : ∀ i < k, γ i = -1) (r : R) (x : ParamTower γ k) :
    equivTower h (r • x) = r • equivTower h x := rfl

/-! ### The coordinate of `1`, the trace form and the norm -/

/-- The coordinate of `1`, as a linear form. -/
def re : ParamTower γ k →ₗ[R] R where
  toFun := Tower.re k
  map_add' x y := by
    change Tower.re k ((show Tower R k from x) + (show Tower R k from y)) = _
    rw [← Tower.dot_one_right, Tower.dot_add_left, Tower.dot_one_right, Tower.dot_one_right]
  map_smul' := Tower.re_smul (k := k)

theorem re_mk (a b : ParamTower γ k) : re (mk a b) = re a := rfl

theorem re_one : re (1 : ParamTower γ k) = 1 := Tower.re_one k

/-- `star x + x` is twice the coordinate of `1`. -/
theorem star_add_self [TrivialStar R] (x : ParamTower γ k) :
    star x + x = (2 * re x) • (1 : ParamTower γ k) :=
  Tower.star_add_self k x

theorem star_eq_smul_one_sub [TrivialStar R] (x : ParamTower γ k) :
    star x = (2 * re x) • (1 : ParamTower γ k) - x := eq_sub_of_add_eq (star_add_self x)

omit [StarRing R] in
/-- The trace form, `re (x * star y)` by `form_eq_re_mul_star`: at level `k + 1` it is the form of
the first halves minus `γ k` times that of the second halves. -/
def form {R : Type u} [CommRing R] {γ : ℕ → R} : {k : ℕ} → ParamTower γ k → ParamTower γ k → R
  | 0, x, y => (show R from x) * (show R from y)
  | k + 1, ⟨a, b⟩, ⟨c, d⟩ =>
    form (γ := γ) (k := k) a c - γ k * form (γ := γ) (k := k) b d

omit [StarRing R] in
theorem form_mk (a b c d : ParamTower γ k) :
    form (mk a b) (mk c d) = form a c - γ k * form b d := rfl

omit [StarRing R] in
theorem form_comm : ∀ {k : ℕ} (x y : ParamTower γ k), form x y = form y x
  | 0, x, y => mul_comm (show R from x) (show R from y)
  | k + 1, x, y => by
    obtain ⟨a, b, rfl⟩ := exists_mk x
    obtain ⟨c, d, rfl⟩ := exists_mk y
    rw [form_mk, form_mk, form_comm a c, form_comm b d]

/-- The norm `N(x) = form x x`. -/
def normSq {R : Type u} [CommRing R] {γ : ℕ → R} {k : ℕ} (x : ParamTower γ k) : R := form x x

omit [StarRing R] in
theorem normSq_mk (a b : ParamTower γ k) : normSq (mk a b) = normSq a - γ k * normSq b := rfl

/-- The trace form is the coordinate of `1` of `x * star y` and of `star x * y`. -/
theorem form_eq_re_mul_star [TrivialStar R] : ∀ {k : ℕ} (x y : ParamTower γ k),
    re (x * star y) = form x y ∧ re (star x * y) = form x y
  | 0, x, y => by
    change (show R from x) * star (show R from y) = (show R from x) * (show R from y) ∧
      star (show R from x) * (show R from y) = (show R from x) * (show R from y)
    rw [star_trivial, star_trivial]
    exact ⟨rfl, rfl⟩
  | k + 1, x, y => by
    obtain ⟨a, b, rfl⟩ := exists_mk x
    obtain ⟨c, d, rfl⟩ := exists_mk y
    simp only [star_mk, mk_mul_mk, re_mk, form_mk, star_neg, neg_mul, mul_neg, smul_neg, map_add,
      map_neg, map_smul, smul_eq_mul, (form_eq_re_mul_star _ _).1, (form_eq_re_mul_star _ _).2,
      form_comm d b, sub_eq_add_neg, and_self]

/-- `x * star x` and `star x * x` are both `N(x) • 1`. -/
theorem mul_star_eq_normSq [TrivialStar R] : ∀ {k : ℕ} (x : ParamTower γ k),
    x * star x = normSq x • (1 : ParamTower γ k) ∧ star x * x = normSq x • (1 : ParamTower γ k)
  | 0, x => by
    change (show R from x) * star (show R from x) = ((show R from x) * (show R from x)) * 1 ∧
      star (show R from x) * (show R from x) = ((show R from x) * (show R from x)) * 1
    rw [star_trivial, mul_one]
    exact ⟨rfl, rfl⟩
  | k + 1, x => by
    obtain ⟨a, b, rfl⟩ := exists_mk x
    simp only [star_mk, mk_mul_mk, star_neg, star_star, neg_mul, mul_neg, smul_neg,
      (mul_star_eq_normSq a).1, (mul_star_eq_normSq a).2, (mul_star_eq_normSq b).2,
      neg_add_cancel, add_neg_cancel, normSq_mk, one_eq_mk, smul_mk, smul_zero, add_smul, neg_smul,
      mul_smul, sub_eq_add_neg, add_mk, neg_mk, neg_zero, add_zero, and_self]

/-- The quadratic identity `x * x = (2 re x) • x - N(x) • 1`. -/
theorem mul_self_eq_smul_sub [TrivialStar R] (x : ParamTower γ k) :
    x * x = (2 * re x) • x - normSq x • (1 : ParamTower γ k) := by
  have h := (mul_star_eq_normSq x).1
  rw [star_eq_smul_one_sub, mul_sub, mul_smul_comm, mul_one] at h
  rw [← h]
  abel

/-! ### The basis -/

/-- The coefficient of `x_p ^ 2` in the norm: the product of `-γ i` over the set bits `i` of `p`. -/
def weight {R : Type u} [CommRing R] (γ : ℕ → R) : (k : ℕ) → BitVec k → R
  | 0, _ => 1
  | k + 1, p =>
    if p.msb then -γ k * weight γ k (p.setWidth k) else weight γ k (p.setWidth k)

omit [StarRing R] in
theorem weight_of_msb {p : BitVec (k + 1)} (h : p.msb = true) :
    weight γ (k + 1) p = -γ k * weight γ k (p.setWidth k) := by
  simp [weight, h]

omit [StarRing R] in
theorem weight_of_not_msb {p : BitVec (k + 1)} (h : p.msb = false) :
    weight γ (k + 1) p = weight γ k (p.setWidth k) := by
  simp [weight, h]

omit [StarRing R] in
theorem weight_zero : ∀ k : ℕ, weight γ k 0#k = 1
  | 0 => rfl
  | k + 1 => by rw [weight_of_not_msb (by simp), BitVec.setWidth_zero, weight_zero k]

/-- The basis element of index `p`, that of `Tower R k`: the top bit selects the half of the
outermost double. -/
def e (γ : ℕ → R) (k : ℕ) (p : BitVec k) : ParamTower γ k := Tower.e R k p

theorem e_succ_of_msb {p : BitVec (k + 1)} (h : p.msb = true) :
    e γ (k + 1) p = mk 0 (e γ k (p.setWidth k)) := Tower.e_succ_of_msb h

theorem e_succ_of_not_msb {p : BitVec (k + 1)} (h : p.msb = false) :
    e γ (k + 1) p = mk (e γ k (p.setWidth k)) 0 := Tower.e_succ_of_not_msb h

theorem e_zero (k : ℕ) : e γ k 0#k = 1 := Tower.e_zero k

theorem star_e [TrivialStar R] (p : BitVec k) :
    star (e γ k p) = if p = 0#k then e γ k p else -e γ k p :=
  Tower.star_e k p

/-- The product of two basis elements: the index is the exclusive or, the sign is that of the
standard tower, and each bit `i` set in both indices contributes the factor `-γ i`. -/
theorem e_mul_e [TrivialStar R] : ∀ (k : ℕ) (p q : BitVec k),
    e γ k p * e γ k q = ((Tower.sign k p q : R) * weight γ k (p &&& q)) • e γ k (p ^^^ q)
  | 0, p, q => by
    change (1 : R) * 1 = ((Tower.sign 0 p q : ℤ) : R) * 1 * 1
    simp [Tower.sign, Tower.negSign]
  | k + 1, p, q => by
    have hx : (p ^^^ q).setWidth k = p.setWidth k ^^^ q.setWidth k := BitVec.setWidth_xor
    have ha : (p &&& q).setWidth k = p.setWidth k &&& q.setWidth k := BitVec.setWidth_and
    cases hp : p.msb <;> cases hq : q.msb
    · have hm : (p ^^^ q).msb = false := by simp [hp, hq]
      have hn : (p &&& q).msb = false := by simp [hp, hq]
      rw [e_succ_of_not_msb hp, e_succ_of_not_msb hq, e_succ_of_not_msb hm, weight_of_not_msb hn,
        hx, ha, Tower.sign, Tower.negSign_of_not_msb_of_not_msb hp hq, ← Tower.sign, mk_mul_mk,
        e_mul_e k, smul_mk]
      simp only [star_zero, zero_mul, mul_zero, smul_zero, add_zero]
    · have hm : (p ^^^ q).msb = true := by simp [hp, hq]
      have hn : (p &&& q).msb = false := by simp [hp, hq]
      rw [e_succ_of_not_msb hp, e_succ_of_msb hq, e_succ_of_msb hm, weight_of_not_msb hn,
        hx, ha, Tower.sign, Tower.negSign_of_not_msb_of_msb hp hq, ← Tower.sign, mk_mul_mk,
        e_mul_e k, smul_mk, BitVec.xor_comm (q.setWidth k), BitVec.and_comm (q.setWidth k)]
      simp only [star_zero, mul_zero, smul_zero, add_zero]
    · have hm : (p ^^^ q).msb = true := by simp [hp, hq]
      have hn : (p &&& q).msb = false := by simp [hp, hq]
      rw [e_succ_of_msb hp, e_succ_of_not_msb hq, e_succ_of_msb hm, weight_of_not_msb hn,
        hx, ha, Tower.sign, Tower.negSign_of_msb_of_not_msb hp hq, mk_mul_mk, star_e, smul_mk]
      by_cases hz : q.setWidth k = 0#k
      · simp only [hz, ↓reduceIte, star_zero, zero_mul, mul_zero, smul_zero, add_zero, zero_add,
          ne_eq, not_true_eq_false, decide_false, Bool.false_xor, Tower.negSign_zero_right,
          e_zero, mul_one, BitVec.and_zero, weight_zero, BitVec.xor_zero, Bool.false_eq_true,
          Int.cast_one, one_smul]
      · simp only [hz, ↓reduceIte, star_zero, zero_mul, mul_zero, smul_zero, add_zero, zero_add,
          ne_eq, not_false_eq_true, decide_true, Bool.true_xor, mul_neg, e_mul_e k, Tower.sign]
        cases Tower.negSign k (p.setWidth k) (q.setWidth k) <;> simp
    · have hm : (p ^^^ q).msb = false := by simp [hp, hq]
      have hn : (p &&& q).msb = true := by simp [hp, hq]
      rw [e_succ_of_msb hp, e_succ_of_msb hq, e_succ_of_not_msb hm, weight_of_msb hn,
        hx, ha, Tower.sign, Tower.negSign_of_msb_of_msb hp hq, mk_mul_mk, star_e, smul_mk]
      by_cases hz : q.setWidth k = 0#k
      · simp only [hz, ↓reduceIte, star_zero, mul_zero, smul_zero, add_zero, zero_add,
          e_zero, one_mul, BitVec.and_zero, weight_zero, BitVec.xor_zero, Int.reduceNeg,
          Int.cast_neg, Int.cast_one, mul_one, neg_mul, neg_neg]
      · simp only [hz, ↓reduceIte, star_zero, mul_zero, smul_zero, add_zero, zero_add, neg_mul,
          e_mul_e k, Tower.sign, BitVec.xor_comm (q.setWidth k), BitVec.and_comm (q.setWidth k)]
        cases Tower.negSign k (q.setWidth k) (p.setWidth k) <;> simp [mul_smul]

/-- The basis of `ParamTower γ k` indexed by `BitVec k`, that of `Tower R k`. -/
noncomputable def basis (γ : ℕ → R) (k : ℕ) : Module.Basis (BitVec k) R (ParamTower γ k) :=
  Tower.basis R k

theorem basis_apply (p : BitVec k) : basis γ k p = e γ k p := Tower.basis_apply R k p

/-- The coordinates of `(a, b)` are those of `a` at top bit `0` and those of `b` at top bit `1`. -/
theorem repr_mk (a b : ParamTower γ k) (s : BitVec k ⊕ BitVec k) :
    (basis γ (k + 1)).repr (mk a b) (Tower.sumEquiv k s) =
      Sum.elim ((basis γ k).repr a) ((basis γ k).repr b) s := by
  have h : ∀ a b : Tower R k, (Tower.basis R (k + 1)).repr (Tower.mk a b) (Tower.sumEquiv k s) =
      Sum.elim ((Tower.basis R k).repr a) ((Tower.basis R k).repr b) s := fun a b => by
    change ((((Tower.basis R k).prod (Tower.basis R k)).map
      (linearEquivProd (Tower R k) R).symm).reindex (Tower.sumEquiv k)).repr
        (CayleyDickson.mk a b) (Tower.sumEquiv k s) = _
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
    cases s <;> rfl
  exact h a b

theorem repr_level_zero (x : ParamTower γ 0) (p : BitVec 0) : (basis γ 0).repr x p = x :=
  @Module.Basis.singleton_repr (BitVec 0) R Tower.uniqueBitVecZero _ x p

/-- `re x` is the coordinate of `x` at index `0`. -/
theorem re_eq_repr : ∀ {k : ℕ} (x : ParamTower γ k), re x = (basis γ k).repr x 0#k
  | 0, x => (repr_level_zero x 0#0).symm
  | k + 1, x => by
    obtain ⟨a, b, rfl⟩ := exists_mk x
    have h0 : 0#(k + 1) = Tower.sumEquiv k (Sum.inl 0#k) :=
      ((Tower.cons_eq_zero_iff false 0#k).2 ⟨rfl, rfl⟩).symm
    rw [re_mk, h0, repr_mk, Sum.elim_inl, re_eq_repr a]

/-- The trace form in coordinates is the diagonal form with coefficients `weight γ k`. -/
theorem form_eq_sum_repr : ∀ {k : ℕ} (x y : ParamTower γ k),
    form x y = ∑ p, weight γ k p * ((basis γ k).repr x p * (basis γ k).repr y p)
  | 0, x, y => by
    rw [Fintype.sum_subsingleton _ 0#0, repr_level_zero, repr_level_zero, weight_zero, one_mul]
    rfl
  | k + 1, x, y => by
    obtain ⟨a, b, rfl⟩ := exists_mk x
    obtain ⟨c, d, rfl⟩ := exists_mk y
    have hl : ∀ q, weight γ (k + 1) (Tower.sumEquiv k (Sum.inl q)) = weight γ k q := fun q => by
      change weight γ (k + 1) (BitVec.cons false q) = _
      rw [weight_of_not_msb (by simp), BitVec.setWidth_cons]
    have hr : ∀ q, weight γ (k + 1) (Tower.sumEquiv k (Sum.inr q)) = -γ k * weight γ k q :=
      fun q => by
        change weight γ (k + 1) (BitVec.cons true q) = _
        rw [weight_of_msb (by simp), BitVec.setWidth_cons]
    rw [form_mk, form_eq_sum_repr a c, form_eq_sum_repr b d, ← (Tower.sumEquiv k).sum_comp,
      Fintype.sum_sum_type]
    simp only [repr_mk, hl, hr, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
      Finset.mul_sum, mul_assoc, sub_eq_add_neg]

/-- The norm in coordinates: `∑ p, weight γ k p * x_p ^ 2`. -/
theorem normSq_eq_sum_repr (x : ParamTower γ k) :
    normSq x = ∑ p, weight γ k p * (basis γ k).repr x p ^ 2 := by
  simp only [normSq, form_eq_sum_repr, sq]

end ParamTower

end CayleyDickson
