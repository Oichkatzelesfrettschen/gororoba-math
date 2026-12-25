/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DoublingFormulas

/-!
# Every sequence of the four doubling formulas gives the Cayley-Dickson tower

Convention: `Tower R n` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower` over a
nonassociative ring `R` with a star. A sequence `f : Fin n → Fin 4` chooses at each level `k + 1`
one of four doubling formulas, numbered as `DOUBLINGS` of `scripts/cd_doubling_formulas.py` in
gororoba-quantum:

    0: (ac - d* b, da + b c*)    1: (ac - d b*, a* d + c b)
    2: (ca - b d*, ad + c* b)    3: (ca - b* d, d a* + b c)

`Tower.seqMul n f` is the product of the tower that applies `f k` at level `k + 1` to the product of
the levels below, with the conjugation `(a, b)* = (a*, -b)` at every level; it is the product that
`built` of that script returns (`ci/compare_doubling_sequences.sh`). `Tower.seqIso n f` is the
additive bijection that applies, at each level, the map of
`GororobaMath.CayleyDickson.DoublingFormulas` for the formula used there: the identity on the halves
for formula 0, `(a, b) ↦ (a, -b*)` for 1,
`(a, b) ↦ (a*, b*)` for 2 and `x ↦ x*` for 3, each after the map of the level below. By induction
on `n` it carries `seqMul n f` to the Cayley-Dickson product, fixes `1` and commutes with the star,
so every sequence of the four formulas gives an algebra with star isomorphic to the tower
(row A5-799 of
gororoba-quantum). The census of the 256 formulas is not stated here.

## Main results

* `Tower.seqIso_star`: `seqIso` commutes with the star.
* `Tower.seqIso_one`: `seqIso` fixes `1`.
* `Tower.seqIso_seqMul`: `seqIso (seqMul x y) = seqIso x * seqIso y`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

variable {R : Type*} [NonAssocRing R] [StarRing R]

/-- The doubling product of formula `i` over a product `m` of the level below; every `i ≥ 3` gives
formula 3, and `seqMul` passes only `i < 4`. -/
def formulaMul {n : ℕ} (i : ℕ) (m : Tower R n → Tower R n → Tower R n) :
    Tower R (n + 1) → Tower R (n + 1) → Tower R (n + 1)
  | ⟨a, b⟩, ⟨c, d⟩ =>
    match i with
    | 0 => mk (m a c - m (star d) b) (m d a + m b (star c))
    | 1 => mk (m a c - m d (star b)) (m (star a) d + m c b)
    | 2 => mk (m c a - m b (star d)) (m a d + m (star c) b)
    | _ + 3 => mk (m c a - m (star b) d) (m d (star a) + m b c)

/-- The product of the tower that uses formula `f k` at level `k + 1`. -/
def seqMul : (n : ℕ) → (Fin n → Fin 4) → Tower R n → Tower R n → Tower R n
  | 0, _ => (· * ·)
  | n + 1, f => formulaMul (f (Fin.last n)).val (seqMul n (fun k => f k.castSucc))

/-- The additive bijection of level `n + 1` that applies `e₁` and `e₂` to the halves. -/
def halvesEquiv {n : ℕ} (e₁ e₂ : Tower R n ≃+ Tower R n) : Tower R (n + 1) ≃+ Tower R (n + 1) where
  toFun x := mk (e₁ (CayleyDickson.re x)) (e₂ (CayleyDickson.im x))
  invFun x := mk (e₁.symm (CayleyDickson.re x)) (e₂.symm (CayleyDickson.im x))
  left_inv := fun ⟨a, b⟩ => by
    change mk (e₁.symm (e₁ a)) (e₂.symm (e₂ b)) = mk a b
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  right_inv := fun ⟨a, b⟩ => by
    change mk (e₁ (e₁.symm a)) (e₂ (e₂.symm b)) = mk a b
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  map_add' := fun ⟨a, b⟩ ⟨c, d⟩ => by
    change mk (e₁ (a + c)) (e₂ (b + d)) = mk (e₁ a) (e₂ b) + mk (e₁ c) (e₂ d)
    rw [map_add, map_add, mk_add_mk]

theorem halvesEquiv_mk {n : ℕ} (e₁ e₂ : Tower R n ≃+ Tower R n) (a b : Tower R n) :
    halvesEquiv e₁ e₂ (mk a b) = mk (e₁ a) (e₂ b) := rfl

/-- The map of level `n + 1` for formula `i`, after the map `p` of the level below. -/
def formulaIso {n : ℕ} (i : ℕ) (p : Tower R n ≃+ Tower R n) : Tower R (n + 1) ≃+ Tower R (n + 1) :=
  match i with
  | 0 => halvesEquiv p p
  | 1 => halvesEquiv p ((p.trans (starAddEquiv (R := Tower R n))).trans (AddEquiv.neg _))
  | 2 =>
    halvesEquiv (p.trans (starAddEquiv (R := Tower R n))) (p.trans (starAddEquiv (R := Tower R n)))
  | _ + 3 => (halvesEquiv p p).trans (starAddEquiv (R := Tower R (n + 1)))

/-- The map of the tower that uses formula `f k` at level `k + 1`. -/
def seqIso : (n : ℕ) → (Fin n → Fin 4) → Tower R n ≃+ Tower R n
  | 0, _ => AddEquiv.refl _
  | n + 1, f => formulaIso (f (Fin.last n)).val (seqIso n (fun k => f k.castSucc))

theorem formulaIso_star {n : ℕ} (i : ℕ) (p : Tower R n ≃+ Tower R n)
    (hp : ∀ a, p (star a) = star (p a)) (x : Tower R (n + 1)) :
    formulaIso i p (star x) = star (formulaIso i p x) := by
  obtain ⟨a, b⟩ := x
  change formulaIso i p (star (mk a b)) = star (formulaIso i p (mk a b))
  match i with
  | 0 =>
    change halvesEquiv p p (star (mk a b)) = star (halvesEquiv p p (mk a b))
    rw [star_mk, halvesEquiv_mk, halvesEquiv_mk, star_mk, hp, map_neg]
  | 1 =>
    change halvesEquiv p ((p.trans starAddEquiv).trans (AddEquiv.neg _)) (star (mk a b)) =
      star (halvesEquiv p ((p.trans starAddEquiv).trans (AddEquiv.neg _)) (mk a b))
    rw [star_mk, halvesEquiv_mk, halvesEquiv_mk, star_mk, hp]
    simp only [AddEquiv.trans_apply, starAddEquiv_apply, AddEquiv.neg_apply, map_neg]
  | 2 =>
    change halvesEquiv (p.trans starAddEquiv) (p.trans starAddEquiv) (star (mk a b)) =
      star (halvesEquiv (p.trans starAddEquiv) (p.trans starAddEquiv) (mk a b))
    rw [star_mk, halvesEquiv_mk, halvesEquiv_mk, star_mk]
    simp only [AddEquiv.trans_apply, starAddEquiv_apply, hp, map_neg]
  | j + 3 =>
    change starAddEquiv (halvesEquiv p p (star (mk a b))) =
      star (starAddEquiv (halvesEquiv p p (mk a b)))
    rw [star_mk, halvesEquiv_mk, halvesEquiv_mk, starAddEquiv_apply, starAddEquiv_apply, star_star,
      star_mk, hp, map_neg, star_star, neg_neg]

theorem seqIso_star : ∀ (n : ℕ) (f : Fin n → Fin 4) (x : Tower R n),
    seqIso n f (star x) = star (seqIso n f x)
  | 0, _, _ => rfl
  | n + 1, _f, x => formulaIso_star _ _ (seqIso_star n _) x

theorem formulaIso_formulaMul {n : ℕ} (i : ℕ) (p : Tower R n ≃+ Tower R n)
    (m : Tower R n → Tower R n → Tower R n) (hp : ∀ a, p (star a) = star (p a))
    (hm : ∀ a c, p (m a c) = p a * p c) (x y : Tower R (n + 1)) :
    formulaIso i p (formulaMul i m x y) = formulaIso i p x * formulaIso i p y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  change formulaIso i p (formulaMul i m (mk a b) (mk c d)) =
    formulaIso i p (mk a b) * formulaIso i p (mk c d)
  match i with
  | 0 =>
    change halvesEquiv p p (mk (m a c - m (star d) b) (m d a + m b (star c))) =
      halvesEquiv p p (mk a b) * halvesEquiv p p (mk c d)
    rw [halvesEquiv_mk, halvesEquiv_mk, halvesEquiv_mk, mk_mul_mk, map_sub, map_add, hm, hm, hm, hm,
      hp, hp]
  | 1 =>
    change halvesEquiv p ((p.trans starAddEquiv).trans (AddEquiv.neg _))
        (mk (m a c - m d (star b)) (m (star a) d + m c b)) =
      halvesEquiv p ((p.trans starAddEquiv).trans (AddEquiv.neg _)) (mk a b) *
        halvesEquiv p ((p.trans starAddEquiv).trans (AddEquiv.neg _)) (mk c d)
    rw [halvesEquiv_mk, halvesEquiv_mk, halvesEquiv_mk]
    simp only [AddEquiv.trans_apply, starAddEquiv_apply, AddEquiv.neg_apply, map_sub, map_add,
      hm, hp]
    have h := negStar_mk_twisted (p a) (p b) (p c) (p d)
    rw [star_add, neg_add] at h
    exact h
  | 2 =>
    change halvesEquiv (p.trans starAddEquiv) (p.trans starAddEquiv)
        (mk (m c a - m b (star d)) (m a d + m (star c) b)) =
      halvesEquiv (p.trans starAddEquiv) (p.trans starAddEquiv) (mk a b) *
        halvesEquiv (p.trans starAddEquiv) (p.trans starAddEquiv) (mk c d)
    rw [halvesEquiv_mk, halvesEquiv_mk, halvesEquiv_mk]
    simp only [AddEquiv.trans_apply, starAddEquiv_apply, map_sub, map_add, hm, hp]
    have h := starHalves_mk_conjugate (p a) (p b) (p c) (p d)
    rw [star_sub, star_add] at h
    exact h
  | j + 3 =>
    change starAddEquiv (halvesEquiv p p (mk (m c a - m (star b) d) (m d (star a) + m b c))) =
      starAddEquiv (halvesEquiv p p (mk a b)) * starAddEquiv (halvesEquiv p p (mk c d))
    rw [halvesEquiv_mk, halvesEquiv_mk, halvesEquiv_mk, starAddEquiv_apply, starAddEquiv_apply,
      starAddEquiv_apply, map_sub, map_add, hm, hm, hm, hm, hp, hp]
    exact star_mk_opposite (p a) (p b) (p c) (p d)

omit [StarRing R] in
theorem halvesEquiv_one_zero {n : ℕ} [StarRing R] (e₁ e₂ : Tower R n ≃+ Tower R n) (h1 : e₁ 1 = 1) :
    halvesEquiv e₁ e₂ (mk 1 0) = mk 1 0 := by
  rw [halvesEquiv_mk, h1, map_zero]

theorem formulaIso_one {n : ℕ} (i : ℕ) (p : Tower R n ≃+ Tower R n) (h1 : p 1 = 1) :
    formulaIso i p 1 = 1 := by
  rw [one_eq_mk]
  match i with
  | 0 => exact halvesEquiv_one_zero p p h1
  | 1 => exact halvesEquiv_one_zero p _ h1
  | 2 =>
    change halvesEquiv (p.trans starAddEquiv) (p.trans starAddEquiv) (mk 1 0) = mk 1 0
    rw [halvesEquiv_mk]
    simp only [AddEquiv.trans_apply, starAddEquiv_apply, h1, star_one, map_zero]
  | j + 3 =>
    change starAddEquiv (halvesEquiv p p (mk 1 0)) = mk 1 0
    rw [halvesEquiv_one_zero p p h1, starAddEquiv_apply, star_mk, star_one, neg_zero]

theorem seqIso_one : ∀ (n : ℕ) (f : Fin n → Fin 4), seqIso (R := R) n f 1 = 1
  | 0, _ => rfl
  | n + 1, _f => formulaIso_one _ _ (seqIso_one n _)

theorem seqIso_seqMul : ∀ (n : ℕ) (f : Fin n → Fin 4) (x y : Tower R n),
    seqIso n f (seqMul n f x y) = seqIso n f x * seqIso n f y
  | 0, _, _, _ => rfl
  | n + 1, _f, x, y =>
    formulaIso_formulaMul _ _ _ (seqIso_star n _) (seqIso_seqMul n _) x y

end Tower

end CayleyDickson
