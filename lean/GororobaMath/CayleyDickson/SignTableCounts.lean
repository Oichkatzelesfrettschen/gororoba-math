/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OddFieldCounts
public import GororobaMath.CayleyDickson.PureDoublingTransport
public import GororobaMath.CayleyDickson.SignTableQuadratic

/-!
# Every sign table on `(Z/2)^n` has the squares of the Cayley-Dickson tower

The quadratic law `x x = (2 x₀) x - N(x) 1` of `SignTable.mul_self` names the unit coordinate and
the sum of squares of `x`, and never the table. The map `x ↦ x x` is therefore the same for every
table with `IsSignTable`, the sign of `CayleyDickson.Tower` among them, and each statement about
squares alone passes from the tower to every table: which elements square to zero, which are
idempotent, and how many of each exist over a finite field with `2 ≠ 0` for `n ≥ 2`. The products of
distinct elements differ from table to table.

## Main results

* `SignTable.mul_self_eq_mul_self`: two sign tables of one size have the same squares.
* `SignTable.mul_self_eq_zero_iff`: over a field with `2 ≠ 0`, `x x = 0` exactly when `x₀ = 0` and
  `N(x) = 0`.
* `SignTable.mul_self_eq_self_iff`: over a field, `x x = x` exactly when `x` is `0` or `1`, or
  `2 x₀ = 1` and `N(x) = 0`.
* `SignTable.iterate_mul_self_eq_zero_iff`: over a field an iterated square of `x` vanishes only
  when `x x = 0`.
* `SignTable.card_square_zero_odd`, `SignTable.card_nontrivial_idempotents_odd`: the two counts of
  `OddFieldCounts` hold for every sign table with `n ≥ 2` over every finite field with `2 ≠ 0`.
* `SignTable.card_flipped_quadratic_ne`, `SignTable.card_flipped_assoc_ne`: the control table of
  `SignTable.flipped` breaks the law at 36 of 81 elements over `F_3` and associativity on 10 of 64
  basis triples, both by kernel evaluation; the whole module builds in 5 seconds.

With `SignTableQuadratic` these state gororoba-quantum's findings row A5-765, apart from the
enumeration over random tables that its record reports.
-/

@[expose] public section

namespace CayleyDickson

namespace SignTable

section Ring

variable {R : Type*} [CommRing R] {n : ℕ} {s t : BitVec n → BitVec n → R}

/-- Two sign tables of one size have the same squares. -/
theorem mul_self_eq_mul_self (hs : IsSignTable s) (ht : IsSignTable t) (x : BitVec n → R) :
    mul s x x = mul t x x := by
  rw [mul_self hs, mul_self ht]

variable [StarRing R] [TrivialStar R]

/-- The coordinates of a square in the tower are the square of the coordinates in every table. -/
theorem repr_mul_self (hs : IsSignTable s) (x : Tower R n) :
    ⇑((Tower.basis R n).repr (x * x)) =
      mul s ⇑((Tower.basis R n).repr x) ⇑((Tower.basis R n).repr x) := by
  rw [repr_mul, mul_self_eq_mul_self (isSignTable_towerSign R n) hs]

omit [TrivialStar R] in
theorem repr_one : ⇑((Tower.basis R n).repr (1 : Tower R n)) = one := by
  funext m
  rw [Tower.repr_one_apply, one, Pi.single_apply]
  exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl

omit [TrivialStar R] in
theorem normSq_repr (x : Tower R n) : normSq ⇑((Tower.basis R n).repr x) = Tower.dot n x x := by
  rw [Tower.dot_eq_sum_repr, normSq]
  exact Finset.sum_congr rfl fun i _ => sq _

end Ring

section Field

variable {F : Type*} [Field F] {n : ℕ} {s : BitVec n → BitVec n → F}

/-- Over a field with `2 ≠ 0`, `x x = 0` exactly when `x₀ = 0` and `N(x) = 0`. -/
theorem mul_self_eq_zero_iff (hs : IsSignTable s) (h2 : (2 : F) ≠ 0) (x : BitVec n → F) :
    mul s x x = 0 ↔ x 0#n = 0 ∧ normSq x = 0 := by
  let : StarRing F := starRingOfComm
  have : TrivialStar F := ⟨fun _ => rfl⟩
  obtain ⟨y, rfl⟩ := (Tower.basis F n).equivFun.surjective x
  simp only [Module.Basis.equivFun_apply]
  rw [← repr_mul_self hs, normSq_repr, ← Tower.re_eq_repr_zero, ← Tower.mul_self_eq_zero_iff h2]
  exact (Tower.basis F n).equivFun.map_eq_zero_iff

/-- Over a field, `x x = x` exactly when `x` is `0` or `1`, or `2 x₀ = 1` and `N(x) = 0`. -/
theorem mul_self_eq_self_iff (hs : IsSignTable s) (x : BitVec n → F) :
    mul s x x = x ↔ x = 0 ∨ x = one ∨ (2 * x 0#n = 1 ∧ normSq x = 0) := by
  let : StarRing F := starRingOfComm
  have : TrivialStar F := ⟨fun _ => rfl⟩
  obtain ⟨y, rfl⟩ := (Tower.basis F n).equivFun.surjective x
  have h0 : (Tower.basis F n).equivFun y = 0 ↔ y = 0 :=
    (Tower.basis F n).equivFun.map_eq_zero_iff
  have h1 : (Tower.basis F n).equivFun y = one ↔ y = 1 := by
    rw [← repr_one]
    exact (Tower.basis F n).equivFun.injective.eq_iff
  rw [h0, h1]
  simp only [Module.Basis.equivFun_apply]
  rw [← repr_mul_self hs, normSq_repr, ← Tower.re_eq_repr_zero, ← Tower.mul_self_eq_self_iff]
  exact (Tower.basis F n).equivFun.injective.eq_iff

/-- Over a field the iterated square of `x` vanishes only when `x x = 0`, for every sign table; with
`m = 2` this is `(x x) (x x) = 0`. The coordinates carry the squaring map of the tower to that of
the table, and with it every iterate. -/
theorem iterate_mul_self_eq_zero_iff (hs : IsSignTable s) {m : ℕ} (hm : 1 ≤ m) (x : BitVec n → F) :
    (fun y => mul s y y)^[m] x = 0 ↔ mul s x x = 0 := by
  let : StarRing F := starRingOfComm
  have : TrivialStar F := ⟨fun _ => rfl⟩
  obtain ⟨y, rfl⟩ := (Tower.basis F n).equivFun.surjective x
  have hc : Function.Semiconj (Tower.basis F n).equivFun (fun z : Tower F n => z * z)
      fun z => mul s z z := fun z => by
    simp only [Module.Basis.equivFun_apply]
    exact repr_mul_self hs z
  have hy : (Tower.basis F n).equivFun (y * y) =
      mul s ((Tower.basis F n).equivFun y) ((Tower.basis F n).equivFun y) := hc y
  rw [← (hc.iterate_right m) y, ← hy, (Tower.basis F n).equivFun.map_eq_zero_iff,
    (Tower.basis F n).equivFun.map_eq_zero_iff]
  exact Tower.iterate_mul_self_eq_zero_iff hm y

variable [Finite F]

/-- The square-zero elements of every sign table with `n ≥ 2` over a finite field with `2 ≠ 0`. -/
theorem card_square_zero_odd (hs : IsSignTable s) (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n) :
    Nat.card {x : BitVec n → F // mul s x x = 0} = Nat.card F ^ (2 ^ n - 2) := by
  let : StarRing F := starRingOfComm
  have : TrivialStar F := ⟨fun _ => rfl⟩
  rw [← Tower.card_square_zero_odd h2 n hn]
  refine (Nat.card_congr ((Tower.basis F n).equivFun.toEquiv.subtypeEquiv fun y => ?_)).symm
  change _ ↔ mul s ⇑((Tower.basis F n).repr y) ⇑((Tower.basis F n).repr y) = 0
  rw [← repr_mul_self hs]
  exact (Tower.basis F n).equivFun.map_eq_zero_iff.symm

/-- The idempotents other than `0` and `1` of every sign table with `n ≥ 2` over a finite field
with `2 ≠ 0`. -/
theorem card_nontrivial_idempotents_odd (hs : IsSignTable s) (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n) :
    Nat.card {x : BitVec n → F // mul s x x = x ∧ x ≠ 0 ∧ x ≠ one} =
      Nat.card F ^ (2 ^ n - 2) + Nat.card F ^ (2 ^ (n - 1) - 1) := by
  let : StarRing F := starRingOfComm
  have : TrivialStar F := ⟨fun _ => rfl⟩
  rw [← Tower.card_nontrivial_idempotents_odd h2 n hn]
  refine (Nat.card_congr ((Tower.basis F n).equivFun.toEquiv.subtypeEquiv fun y => ?_)).symm
  have hi : Function.Injective fun z : Tower F n => ⇑((Tower.basis F n).repr z) :=
    (Tower.basis F n).equivFun.injective
  change _ ↔ mul s ⇑((Tower.basis F n).repr y) ⇑((Tower.basis F n).repr y) =
    ⇑((Tower.basis F n).repr y) ∧ ⇑((Tower.basis F n).repr y) ≠ 0 ∧
      ⇑((Tower.basis F n).repr y) ≠ one
  rw [← repr_mul_self hs, ← repr_one]
  exact and_congr hi.eq_iff.symm (and_congr
    (not_congr (Tower.basis F n).equivFun.map_eq_zero_iff).symm (not_congr hi.eq_iff).symm)

end Field

section Control

/-- Over `F_3` the quaternion table with the entry at `(1, 2)` negated breaks the quadratic law at
36 of the 81 elements: the table contributes `-2 x₁ x₂ e₃`, nonzero exactly when `x₁` and `x₂` are.
-/
theorem card_flipped_quadratic_ne :
    (Finset.univ.filter fun x : BitVec 2 → ZMod 3 =>
      mul (fun i j => (flipped i j : ZMod 3)) x x ≠
        (2 * x 0#2) • x - normSq x • one).card = 36 := by
  decide +kernel

/-- The same table fails associativity on 10 of the 64 triples of basis vectors. -/
theorem card_flipped_assoc_ne :
    (Finset.univ.filter fun t : BitVec 2 × BitVec 2 × BitVec 2 =>
      mul flipped (mul flipped (Pi.single t.1 1) (Pi.single t.2.1 1)) (Pi.single t.2.2 1) ≠
        mul flipped (Pi.single t.1 1) (mul flipped (Pi.single t.2.1 1) (Pi.single t.2.2 1))).card =
      10 := by
  decide +kernel

end Control

end SignTable

end CayleyDickson
