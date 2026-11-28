/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Alternative
public import GororobaMath.CayleyDickson.AssociatorCensus

/-!
# Basis triples with a nonzero associator

Convention: `Tower R k` and its basis `Tower.e R k p` are those of
`GororobaMath.CayleyDickson.Tower`, the associator is
`associator a b c = (a * b) * c - a * (b * c)` (`Associator.lean`), and
`Tower.assocPhase p q x` is `true` when `e p * (e q * e x)` and `(e p * e q) * e x` carry
opposite signs (`AssociatorPhase.lean`). The results read over every nonassociative ring with
a star; the nonzero criterion and the count assume `2 ≠ 0`.

By `Tower.e_mul_e_mul_e` the associator of three basis elements is twice `(e p * e q) * e x`
when the phase holds and zero otherwise, and `(e p * e q) * e x` is a signed basis element, so
with `2 ≠ 0` the associator is nonzero exactly at the phase-true triples. A triple with an index
`0` holds the identity `e 0 = 1` and has associator zero, so every triple with a nonzero
associator is a triple of imaginary units, and the census `Tower.card_assocPhase_true` counts
the ordered triples of imaginary basis units with a nonzero associator.

## Main results

* `Tower.associator_e_e_e_eq_ite`: the associator of `e p`, `e q`, `e x` is
  `2 • ((e p * e q) * e x)` when `assocPhase p q x` holds and `0` otherwise.
* `Tower.associator_e_e_e_ne_zero_iff`: with `2 ≠ 0`, the associator is nonzero exactly
  when `assocPhase p q x` holds.
* `Tower.ne_zero_of_associator_e_e_e_ne_zero`: a nonzero associator of basis elements has
  three nonzero indices.
* `Tower.independent_of_associator_e_e_e_ne_zero`: its indices are moreover pairwise distinct
  with `p ^^^ q ≠ x`.
* `Tower.card_associator_e_e_e_ne_zero`: at level `k + 1`, with `2 ≠ 0`, twice the number of
  ordered index triples with a nonzero associator is `(D - 2) (D - 4) (D + 6)` for
  `D = 2^(k+1)`, the count of gororoba-quantum's findings row A5-649 over every such ring.
* `Tower.card_independent_triples`: the ordered index triples independent over the two-element
  field number `(2^k - 1) (2^k - 2) (2^k - 4)`.
* `Tower.card_independent_assocPhase_false`: at level `k + 3`, twice the number of independent
  triples with phase `false` is `(D - 2) (D - 4) (D - 8)`, `D = 2^(k+3)`: `0` at the octonions and
  `672` at `D = 16`.
* `Tower.card_independent_associator_e_e_e_eq_zero`: the same count for a zero associator, with
  `2 ≠ 0`; in characteristic two every basis associator vanishes.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [NonAssocRing R] [StarRing R]

/-- The associator of three basis elements is twice `(e p * e q) * e x` at a phase-true triple
and zero at every other triple. -/
theorem associator_e_e_e_eq_ite {k : ℕ} (p q x : BitVec k) :
    associator (e R k p) (e R k q) (e R k x) =
      if assocPhase p q x then (2 : ℤ) • (e R k p * e R k q * e R k x) else 0 := by
  unfold associator
  rw [e_mul_e_mul_e]
  split_ifs
  · rw [sub_neg_eq_add, two_zsmul]
  · exact sub_self _

/-- The product `(e p * e q) * e x` is the basis element of index `p ^^^ q ^^^ x` or its
negative. -/
theorem e_mul_e_mul_e_eq_or_eq_neg {k : ℕ} (p q x : BitVec k) :
    e R k p * e R k q * e R k x = e R k (p ^^^ q ^^^ x) ∨
      e R k p * e R k q * e R k x = -e R k (p ^^^ q ^^^ x) := by
  rw [e_mul_e k p q]
  split_ifs
  · rw [neg_mul, e_mul_e k (p ^^^ q) x]
    split_ifs
    · exact Or.inl (neg_neg _)
    · exact Or.inr rfl
  · rw [e_mul_e k (p ^^^ q) x]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- With `2 ≠ 0`, the associator of three basis elements is nonzero exactly at the phase-true
triples. -/
theorem associator_e_e_e_ne_zero_iff (h2 : (2 : R) ≠ 0) {k : ℕ} (p q x : BitVec k) :
    associator (e R k p) (e R k q) (e R k x) ≠ 0 ↔ assocPhase p q x = true := by
  rw [associator_e_e_e_eq_ite]
  cases hph : assocPhase p q x
  · simp
  · simp only [↓reduceIte, ne_eq, iff_true]
    rcases e_mul_e_mul_e_eq_or_eq_neg (R := R) p q x with h | h
    · rw [h]
      exact two_zsmul_e_ne_zero h2 k _
    · rw [h, smul_neg, neg_eq_zero]
      exact two_zsmul_e_ne_zero h2 k _

/-- A nonzero associator of three basis elements has three nonzero indices: the basis element of
index `0` is the identity. -/
theorem ne_zero_of_associator_e_e_e_ne_zero {k : ℕ} {p q x : BitVec k}
    (h : associator (e R k p) (e R k q) (e R k x) ≠ 0) : p ≠ 0#k ∧ q ≠ 0#k ∧ x ≠ 0#k := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h

/-- A nonzero associator of three basis elements has an independent index triple: the indices
are nonzero and pairwise distinct, and `p ^^^ q ≠ x`, so `p`, `q`, `x` span a
three-dimensional subspace of `BitVec k` over the two-element field. A dependent triple has phase
`false` (`assocPhase_eq_false_of_dependent`), so its associator is zero. -/
theorem independent_of_associator_e_e_e_ne_zero {k : ℕ} {p q x : BitVec k}
    (h : associator (e R k p) (e R k q) (e R k x) ≠ 0) :
    p ≠ 0#k ∧ q ≠ 0#k ∧ x ≠ 0#k ∧ p ≠ q ∧ p ≠ x ∧ q ≠ x ∧ p ^^^ q ≠ x := by
  by_contra hc
  simp only [ne_eq, not_and_or, not_not] at hc
  rw [associator_e_e_e_eq_ite, assocPhase_eq_false_of_dependent hc] at h
  exact h rfl

open Classical in
/-- At level `k + 1`, with `2 ≠ 0`, twice the number of ordered index triples whose basis
elements have a nonzero associator is `(D - 2) (D - 4) (D + 6)`, `D = 2^(k+1)`. Each such
triple consists of imaginary units (`ne_zero_of_associator_e_e_e_ne_zero`). -/
theorem card_associator_e_e_e_ne_zero (h2 : (2 : R) ≠ 0) (k : ℕ) :
    2 * ((Finset.univ.filter fun t : BitVec (k + 1) × BitVec (k + 1) × BitVec (k + 1) =>
        associator (e R (k + 1) t.1) (e R (k + 1) t.2.1) (e R (k + 1) t.2.2) ≠ 0).card : ℤ) =
      (2 ^ (k + 1) - 2) * (2 ^ (k + 1) - 4) * (2 ^ (k + 1) + 6) := by
  rw [Finset.filter_congr fun t _ => associator_e_e_e_ne_zero_iff h2 t.1 t.2.1 t.2.2]
  exact card_assocPhase_true k

/-- The values `x` avoiding four distinct values of `BitVec k` number `2^k - 4`. -/
private theorem card_filter_ne_of_four {k : ℕ} {a b c d : BitVec k} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Finset.univ.filter fun x : BitVec k => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d).card = 2 ^ k - 4 := by
  have hs : (Finset.univ.filter fun x : BitVec k => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) =
      ((((Finset.univ.erase a).erase b).erase c).erase d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    tauto
  rw [hs, Finset.card_erase_of_mem (by simp [hcd.symm, hbd.symm, had.symm]),
    Finset.card_erase_of_mem (by simp [hbc.symm, hac.symm]),
    Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_bitVec]
  omega

/-- The ordered index triples of `BitVec k` that are linearly independent over the two-element
field, nonzero and pairwise distinct with `p ^^^ q ≠ x`, number `(2^k - 1) (2^k - 2) (2^k - 4)`:
`x` avoids the four distinct values `0`, `p`, `q`, `p ^^^ q`. -/
theorem card_independent_triples (k : ℕ) :
    (Finset.univ.filter fun t : BitVec k × BitVec k × BitVec k =>
        t.1 ≠ 0#k ∧ t.2.1 ≠ 0#k ∧ t.2.2 ≠ 0#k ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          t.1 ^^^ t.2.1 ≠ t.2.2).card = (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 4) := by
  have e1 : ∀ a b : BitVec k, (a ^^^ b = 0#k) ↔ a = b := fun a b => BitVec.xor_eq_zero_iff
  have e2 : ∀ a b : BitVec k, (a = a ^^^ b) ↔ b = 0#k := fun a b =>
    eq_comm.trans xor_left_eq_self_iff
  have inner : ∀ p q : BitVec k, (∑ x : BitVec k,
      if p ≠ 0#k ∧ q ≠ 0#k ∧ x ≠ 0#k ∧ p ≠ q ∧ p ≠ x ∧ q ≠ x ∧ p ^^^ q ≠ x then 1 else 0) =
      if p ≠ 0#k ∧ q ≠ 0#k ∧ p ≠ q then 2 ^ k - 4 else 0 := by
    intro p q
    split_ifs with h
    · obtain ⟨hp, hq, hpq⟩ := h
      have h0pq : (0#k : BitVec k) ≠ p ^^^ q := fun h' => hpq ((e1 p q).1 h'.symm)
      have hppq : p ≠ p ^^^ q := fun h' => hq ((e2 p q).1 h')
      have hqpq : q ≠ p ^^^ q := fun h' => hp ((e2 q p).1 (by rw [BitVec.xor_comm]; exact h'))
      rw [← card_filter_ne_of_four (Ne.symm hp) (Ne.symm hq) h0pq hpq hppq hqpq, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ne_eq, hp, hq, hpq, not_false_eq_true, true_and, eq_comm (a := p) (b := x),
        eq_comm (a := q) (b := x), eq_comm (a := p ^^^ q) (b := x)]
    · exact Finset.sum_eq_zero fun x _ =>
        ite_eq_right_iff.mpr fun hc => (h ⟨hc.1, hc.2.1, hc.2.2.2.1⟩).elim
  have middle : ∀ p : BitVec k, (∑ q : BitVec k,
      if p ≠ 0#k ∧ q ≠ 0#k ∧ p ≠ q then 2 ^ k - 4 else 0) =
      if p ≠ 0#k then (2 ^ k - 2) * (2 ^ k - 4) else 0 := by
    intro p
    split_ifs with hp
    · have hset : (Finset.univ.filter fun q : BitVec k => p ≠ 0#k ∧ q ≠ 0#k ∧ p ≠ q) =
          (Finset.univ.erase 0#k).erase p := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun h => ⟨Ne.symm h.2.2, h.2.1⟩, fun h => ⟨hp, h.2, Ne.symm h.1⟩⟩
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hset,
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_bitVec,
        show 2 ^ k - 1 - 1 = 2 ^ k - 2 by omega]
    · exact Finset.sum_eq_zero fun q _ => ite_eq_right_iff.mpr fun hc => (hp hc.1).elim
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp only [inner, middle]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_bitVec, mul_assoc]

/-- At level `k + 3`, with `D = 2^(k+3)`, twice the number of independent ordered index triples
with phase `false` is `(D - 2) (D - 4) (D - 8)`: the phase-true triples are independent
(`assocPhase_eq_false_of_dependent`), number `(D - 2) (D - 4) (D + 6) / 2`
(`card_assocPhase_true`), and leave `(D - 1) (D - 2) (D - 4) - (D - 2) (D - 4) (D + 6) / 2` of the
independent triples (`card_independent_triples`). The count is `0` at the octonions and `672` at
`D = 16`. -/
theorem card_independent_assocPhase_false (k : ℕ) :
    2 * ((Finset.univ.filter fun t : BitVec (k + 3) × BitVec (k + 3) × BitVec (k + 3) =>
        (t.1 ≠ 0#(k + 3) ∧ t.2.1 ≠ 0#(k + 3) ∧ t.2.2 ≠ 0#(k + 3) ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
          t.2.1 ≠ t.2.2 ∧ t.1 ^^^ t.2.1 ≠ t.2.2) ∧ assocPhase t.1 t.2.1 t.2.2 = false).card : ℤ) =
      (2 ^ (k + 3) - 2) * (2 ^ (k + 3) - 4) * (2 ^ (k + 3) - 8) := by
  set I := Finset.univ.filter fun t : BitVec (k + 3) × BitVec (k + 3) × BitVec (k + 3) =>
    t.1 ≠ 0#(k + 3) ∧ t.2.1 ≠ 0#(k + 3) ∧ t.2.2 ≠ 0#(k + 3) ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      t.2.1 ≠ t.2.2 ∧ t.1 ^^^ t.2.1 ≠ t.2.2 with hI
  have hsplit := Finset.card_filter_add_card_filter_not (s := I)
    (fun t => assocPhase t.1 t.2.1 t.2.2 = true)
  have htrue : I.filter (fun t => assocPhase t.1 t.2.1 t.2.2 = true) =
      Finset.univ.filter fun t : BitVec (k + 3) × BitVec (k + 3) × BitVec (k + 3) =>
        assocPhase t.1 t.2.1 t.2.2 = true := by
    rw [hI, Finset.filter_filter]
    refine Finset.filter_congr fun t _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hc
    simp only [ne_eq, not_and_or, not_not] at hc
    rw [assocPhase_eq_false_of_dependent hc] at h
    exact Bool.false_ne_true h
  have hfalse : I.filter (fun t => ¬ assocPhase t.1 t.2.1 t.2.2 = true) =
      Finset.univ.filter fun t : BitVec (k + 3) × BitVec (k + 3) × BitVec (k + 3) =>
        (t.1 ≠ 0#(k + 3) ∧ t.2.1 ≠ 0#(k + 3) ∧ t.2.2 ≠ 0#(k + 3) ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
          t.2.1 ≠ t.2.2 ∧ t.1 ^^^ t.2.1 ≠ t.2.2) ∧ assocPhase t.1 t.2.1 t.2.2 = false := by
    rw [hI, Finset.filter_filter]
    simp only [Bool.not_eq_true]
  rw [htrue, hfalse, hI, card_independent_triples] at hsplit
  have hT := card_assocPhase_true (k + 2)
  have hD : 8 ≤ 2 ^ (k + 3) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZ : ((2 ^ (k + 3) - 1) * (2 ^ (k + 3) - 2) * (2 ^ (k + 3) - 4) : ℕ) =
      ((2 : ℤ) ^ (k + 3) - 1) * (2 ^ (k + 3) - 2) * (2 ^ (k + 3) - 4) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ (k + 3)), Nat.cast_sub (by omega : 2 ≤ 2 ^ (k + 3)),
      Nat.cast_sub (by omega : 4 ≤ 2 ^ (k + 3))]
    ring
  have hsplitZ := congrArg (fun n : ℕ => (n : ℤ)) hsplit
  simp only [Nat.cast_add] at hsplitZ
  rw [hZ] at hsplitZ
  linear_combination 2 * hsplitZ - hT

open Classical in
/-- At level `k + 3`, with `2 ≠ 0`, twice the number of independent ordered index triples whose
basis elements have a zero associator is `(D - 2) (D - 4) (D - 8)`, `D = 2^(k+3)`: `0` at the
octonions, `672` at `D = 16`. In characteristic two every associator of basis elements vanishes
(`associator_e_e_e_eq_ite`), so the hypothesis cannot be dropped. -/
theorem card_independent_associator_e_e_e_eq_zero (h2 : (2 : R) ≠ 0) (k : ℕ) :
    2 * ((Finset.univ.filter fun t : BitVec (k + 3) × BitVec (k + 3) × BitVec (k + 3) =>
        (t.1 ≠ 0#(k + 3) ∧ t.2.1 ≠ 0#(k + 3) ∧ t.2.2 ≠ 0#(k + 3) ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
          t.2.1 ≠ t.2.2 ∧ t.1 ^^^ t.2.1 ≠ t.2.2) ∧
          associator (e R (k + 3) t.1) (e R (k + 3) t.2.1) (e R (k + 3) t.2.2) = 0).card : ℤ) =
      (2 ^ (k + 3) - 2) * (2 ^ (k + 3) - 4) * (2 ^ (k + 3) - 8) := by
  rw [← card_independent_assocPhase_false k]
  congr 3
  refine Finset.filter_congr fun t _ => and_congr_right fun _ => ?_
  rw [← not_iff_not, ← ne_eq, associator_e_e_e_ne_zero_iff h2, Bool.not_eq_false]

end Tower

end CayleyDickson
