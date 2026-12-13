/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SingularKernel
public import GororobaMath.CayleyDickson.Quaternion
public import GororobaMath.CayleyDickson.TraceForm

/-!
# Quaternion planes from two local product identities

Two orthogonal imaginary units generate an associative quaternion copy
when the two repeated-factor identities hold on the pair. The ambient
tower may fail alternativity on other inputs.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

structure QuaternionPair (a b : Tower R k) : Prop where
  left_pure : re k a = 0
  right_pure : re k b = 0
  left_unit : dot k a a = 1
  right_unit : dot k b b = 1
  orthogonal : dot k a b = 0
  left_repeat : a * (a * b) = -b
  right_repeat : a * b * b = -a

namespace QuaternionPair

variable {a b : Tower R k}

def axis (a b : Tower R k) (i : BitVec 2) : Tower R k :=
  if i = 0 then 1 else if i = 1 then a else if i = 2 then b else a * b

noncomputable def embed (a b : Tower R k) : Tower R 2 →ₗ[R] Tower R k :=
  (basis R 2).constr R (axis a b)

omit [TrivialStar R] in
theorem embed_e (i : BitVec 2) : embed a b (e R 2 i) = axis a b i := by
  rw [← basis_apply, embed, Module.Basis.constr_basis]

theorem product_pure (h : QuaternionPair a b) : re k (a * b) = 0 := by
  rw [re_mul_of_re_eq_zero_left h.left_pure, h.orthogonal, neg_zero]

theorem product_unit (h : QuaternionPair a b) : dot k (a * b) (a * b) = 1 := by
  rw [dot_mul_left_of_star_eq_neg (star_eq_neg_of_re_eq_zero h.left_pure),
    h.left_repeat, dot_neg_right, neg_neg, h.right_unit]

private theorem cases_four (i : BitVec 2) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

theorem axis_dot (h : QuaternionPair a b) (i j : BitVec 2) :
    dot k (axis a b i) (axis a b j) = if i = j then 1 else 0 := by
  have da : dot k (a * b) a = 0 := by rw [dot_mul_self_left, h.right_pure, mul_zero]
  have db : dot k (a * b) b = 0 := by rw [dot_mul_self_right, h.left_pure, mul_zero]
  rcases cases_four i with rfl | rfl | rfl | rfl <;>
    rcases cases_four j with rfl | rfl | rfl | rfl <;>
    simp [axis, dot_one_right, re_one, h.left_pure, h.right_pure, h.left_unit,
      h.right_unit, h.orthogonal, h.product_unit, h.product_pure, da, db,
      dot_comm k (1 : Tower R k), dot_comm k b a, dot_comm k a (a*b), dot_comm k b (a*b)]

omit [TrivialStar R] in
theorem embed_one : embed a b 1 = 1 := by
  rw [← e_zero (R := R) 2, embed_e]
  rfl

theorem embed_mul_basis (h : QuaternionPair a b) (i j : BitVec 2) :
    embed a b (e R 2 i * e R 2 j) = embed a b (e R 2 i) * embed a b (e R 2 j) := by
  have da : dot k (a * b) a = 0 := by rw [dot_mul_self_left, h.right_pure, mul_zero]
  have db : dot k b (a * b) = 0 := by
    rw [dot_comm, dot_mul_self_right, h.left_pure, mul_zero]
  have ca := mul_comm_neg_of_dot_eq_zero h.product_pure h.left_pure da
  have bc := mul_comm_neg_of_dot_eq_zero h.right_pure h.product_pure db
  have ba := mul_comm_neg_of_dot_eq_zero h.right_pure h.left_pure
    ((dot_comm k b a).trans h.orthogonal)
  rw [e_mul_e, embed_e, embed_e]
  rcases cases_four i with rfl | rfl | rfl | rfl <;>
    rcases cases_four j with rfl | rfl | rfl | rfl <;>
    simp [negSign, BitVec.msb, embed_one, embed_e, axis, ba, bc, ca, h.left_repeat, h.right_repeat,
      mul_self_eq_neg_smul_of_re_eq_zero h.left_pure,
      mul_self_eq_neg_smul_of_re_eq_zero h.right_pure,
      mul_self_eq_neg_smul_of_re_eq_zero h.product_pure,
      h.left_unit, h.right_unit, h.product_unit]

theorem embed_mul (h : QuaternionPair a b) (x y : Tower R 2) :
    embed a b (x * y) = embed a b x * embed a b y := by
  rw [← (basis R 2).sum_repr x, ← (basis R 2).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, basis_apply, smul_mul_assoc',
    mul_smul_comm', map_smul, h.embed_mul_basis]

theorem coordinate (h : QuaternionPair a b) (x : Tower R 2) (i : BitVec 2) :
    dot k (embed a b x) (axis a b i) = (basis R 2).repr x i := by
  conv_lhs => rw [← (basis R 2).sum_repr x]
  rw [map_sum]
  have ds (s : Finset (BitVec 2)) (f : BitVec 2 → Tower R k) :
      dot k (∑ j ∈ s, f j) (axis a b i) = ∑ j ∈ s, dot k (f j) (axis a b i) := by
    induction s using Finset.induction_on with
    | empty => simp [dot_zero_left]
    | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, dot_add_left, ih]
  rw [ds]
  simp [map_smul, basis_apply, embed_e, dot_smul_left, h.axis_dot]

theorem injective (h : QuaternionPair a b) : Function.Injective (embed a b) := by
  intro x y e
  apply (basis R 2).repr.injective
  ext i
  rw [← h.coordinate, ← h.coordinate, e]

theorem associative (h : QuaternionPair a b) {x y z : Tower R k}
    (hx : x ∈ LinearMap.range (embed a b)) (hy : y ∈ LinearMap.range (embed a b))
    (hz : z ∈ LinearMap.range (embed a b)) : x * y * z = x * (y * z) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨w, rfl⟩ := hz
  rw [← h.embed_mul, ← h.embed_mul, ← h.embed_mul, ← h.embed_mul, mul_assoc_two]

def perp (a b : Tower R k) : Submodule R (Tower R k) where
  carrier := {x | ∀ q, dot k x (embed a b q) = 0}
  add_mem' := by
    intro x y hx hy q
    rw [dot_add_left, hx q, hy q, add_zero]
  zero_mem' := fun _ => dot_zero_left _ _
  smul_mem' := by
    intro r x hx q
    rw [dot_smul_left, hx q, mul_zero]

theorem perp_stable (h : QuaternionPair a b) {u x : Tower R k}
    (hu : u ∈ LinearMap.range (embed a b)) (hx : x ∈ perp a b) :
    u * x ∈ perp a b ∧ x * u ∈ perp a b := by
  have hs : star u ∈ LinearMap.range (embed a b) := by
    rw [star_eq_smul_one_sub]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ⟨1, embed_one⟩) hu
  obtain ⟨v, hv⟩ := hs
  change ∀ q, dot k x (embed a b q) = 0 at hx
  constructor
  · intro q
    rw [(dot_mul_adjoint k u x _).1, ← hv, ← h.embed_mul, hx]
  · intro q
    rw [(dot_mul_adjoint k x u _).2, ← hv, ← h.embed_mul, hx]

omit [TrivialStar R] in
theorem mem_perp {x : Tower R k} :
    x ∈ perp a b ↔ ∀ i, dot k x (axis a b i) = 0 := by
  constructor
  · intro hx i
    rw [← embed_e]
    exact hx _
  intro hx q
  rw [← (basis R 2).sum_repr q, map_sum]
  generalize (Finset.univ : Finset (BitVec 2)) = s
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_right]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, dot_add_right, ih, map_smul, basis_apply, embed_e,
      dot_smul_right, hx, mul_zero, add_zero]

theorem complementary (h : QuaternionPair a b) :
    IsCompl (LinearMap.range (embed a b)) (perp a b) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨q, rfl⟩ hx
    have hq : q = 0 := by
      apply (basis R 2).repr.injective
      ext i
      rw [← h.coordinate, mem_perp.mp hx i, map_zero, Finsupp.zero_apply]
    rw [hq, map_zero]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    let q := (basis R 2).equivFun.symm (fun i => dot k x (axis a b i))
    apply Submodule.mem_sup.mpr
    refine ⟨embed a b q, ⟨q, rfl⟩, x - embed a b q, mem_perp.mpr ?_, add_sub_cancel ..⟩
    intro i
    rw [sub_eq_add_neg, dot_add_left, dot_neg_left, h.coordinate]
    have eq := congrFun ((basis R 2).equivFun.apply_symm_apply
      (fun j => dot k x (axis a b j))) i
    exact add_neg_eq_zero.mpr eq.symm

end QuaternionPair
end CayleyDickson.Tower
