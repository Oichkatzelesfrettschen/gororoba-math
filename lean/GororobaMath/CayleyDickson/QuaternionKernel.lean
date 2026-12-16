/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Derivation
public import GororobaMath.CayleyDickson.Quaternion
public import GororobaMath.CayleyDickson.AnnihilatorSymmetry

/-!
# A quaternion subalgebra as the kernel of an octonion derivation

Left multiplication by a pure quaternion on the second half differentiates
the doubled product. A unit with square −1 makes the kernel exactly the first half.
-/

@[expose] public section
namespace CayleyDickson.Tower

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K]

def quaternionAction (u : Tower K 2) : Tower K 3 →ₗ[K] Tower K 3 where
  toFun x := mk 0 (u * x.im)
  map_add' x y := by
    change mk 0 (u * (x.im + y.im)) = mk 0 (u * x.im) + mk 0 (u * y.im)
    rw [add_mk, zero_add, mul_add]
  map_smul' r x := by
    change mk 0 (u * (r • x.im)) = r • mk 0 (u * x.im)
    rw [smul_mk, smul_zero, mul_smul_comm']

theorem quaternionAction_mk (u a b : Tower K 2) :
    quaternionAction u (mk a b) = mk 0 (u * b) := rfl

theorem quaternionAction_leibniz (u : Tower K 2) (hu : star u = -u) :
    quaternionAction u ∈ leibnizSubmodule K 3 := by
  rw [mem_leibnizSubmodule]
  rintro ⟨a,b⟩ ⟨c,d⟩
  change quaternionAction u (mk a b * mk c d) =
    quaternionAction u (mk a b) * mk c d + mk a b * quaternionAction u (mk c d)
  simp only [mk_mul_mk, quaternionAction_mk, add_mk, mk_inj, star_mul, star_zero, hu,
    mul_zero, zero_mul, zero_add, add_zero, zero_sub, mul_neg, neg_mul, neg_neg,
    mul_add, mul_assoc_two]
  exact ⟨(neg_add_cancel _).symm, add_comm _ _⟩

theorem exists_quaternion_kernel (K : Type*) [Field K] [StarRing K] [TrivialStar K] :
    ∃ D ∈ leibnizSubmodule K 3, (∀ x, D (star x) = star (D x)) ∧
      ∀ a b : Tower K 2, D (mk a b) = 0 ↔ b = 0 := by
  let u : Tower K 2 := mk 0 1
  have hu : star u = -u := by simp [u, star_mk, neg_mk]
  have sq : u * u = -1 := by
    rw [show u = mk 0 1 from rfl, mk_mul_mk, one_eq_mk 1, neg_mk]
    simp
  refine ⟨quaternionAction u, quaternionAction_leibniz u hu, ?_, fun a b => ?_⟩
  · rintro ⟨a,b⟩
    change quaternionAction u (star (mk a b)) = star (quaternionAction u (mk a b))
    rw [star_mk, quaternionAction_mk, quaternionAction_mk, star_mk, star_zero, mul_neg]
  rw [quaternionAction_mk, zero_eq_mk 2, mk_inj, and_iff_right rfl]
  constructor
  · intro h
    have t := congrArg (u * ·) h
    rwa [← mul_assoc_two, sq, neg_one_mul, mul_zero, neg_eq_zero] at t
  · rintro rfl
    exact mul_zero _

private def doubleLinear {m n : ℕ} (f : Tower K m →ₗ[K] Tower K n) :
    Tower K (m + 1) →ₗ[K] Tower K (n + 1) where
  toFun := CayleyDickson.map f
  map_add' := CayleyDickson.map_add f.toAddMonoidHom
  map_smul' := CayleyDickson.map_smul f

omit [TrivialStar K] in
private theorem doubleLinear_mk {m n : ℕ} (f : Tower K m →ₗ[K] Tower K n)
    (x y : Tower K m) : doubleLinear f (mk x y) = mk (f x) (f y) := rfl

omit [TrivialStar K] in
private theorem doubleLinear_star {m n : ℕ} (f : Tower K m →ₗ[K] Tower K n)
    (h : ∀ x, f (star x) = star (f x)) (x : Tower K (m + 1)) :
    doubleLinear f (star x) = star (doubleLinear f x) :=
  CayleyDickson.map_star f h (_root_.map_neg f) x

/-- Insert the lower quaternion copy at the octonion stage and retain
both coordinates of every later doubling. -/
def quaternionInsertion (K : Type*) [Field K] [StarRing K] :
    (n : ℕ) → Tower K (2 + n) → Tower K (2 + n + 1)
  | 0, x => mk x 0
  | n + 1, ⟨a,b⟩ => mk (quaternionInsertion K n a) (quaternionInsertion K n b)

omit [TrivialStar K] in
theorem quaternionInsertion_mk (n : ℕ) (x y : Tower K (2 + n)) :
    quaternionInsertion K (n + 1) (mk x y) =
      mk (quaternionInsertion K n x) (quaternionInsertion K n y) := rfl

omit [TrivialStar K] in
theorem quaternionInsertion_units (n : ℕ) :
    quaternionInsertion K n 0 = 0 ∧ quaternionInsertion K n 1 = 1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [zero_eq_mk (2 + n), one_eq_mk (2 + n), quaternionInsertion_mk,
      quaternionInsertion_mk, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

omit [TrivialStar K] in
theorem quaternionInsertion_axis (n : ℕ) :
    quaternionInsertion K (n + 1) (mk 0 1) = mk 0 1 := by
  rw [quaternionInsertion_mk, (quaternionInsertion_units n).1, (quaternionInsertion_units n).2]

/-- The lower quaternion copy at the octonion stage extends to a unital,
star-preserving embedding whose image equals a derivation kernel. -/
theorem exists_tower_kernel (K : Type*) [Field K] [StarRing K] [TrivialStar K] (n : ℕ) :
    ∃ D ∈ leibnizSubmodule K (2 + n + 1), (∀ x, D (star x) = star (D x)) ∧
      ∃ f : Tower K (2 + n) →ₗ[K] Tower K (2 + n + 1),
        (∀ x, f x = quaternionInsertion K n x) ∧ f 1 = 1 ∧ Function.Injective f ∧
        (∀ x, f (star x) = star (f x)) ∧ (∀ x y, f (x * y) = f x * f y) ∧
        ∀ z, D z = 0 ↔ ∃ x, f x = z := by
  induction n with
  | zero =>
    obtain ⟨D,hd,hs,hk⟩ := exists_quaternion_kernel K
    let f : Tower K 2 →ₗ[K] Tower K 3 :=
      { toFun := fun x => mk x 0
        map_add' := by intros; rw [add_mk, zero_add]
        map_smul' := by intros; rw [RingHom.id_apply, smul_mk, smul_zero] }
    refine ⟨D,hd,hs,f,fun _ => rfl,rfl,?_,?_,?_,?_⟩
    · exact fun _ _ h => (mk_inj.mp h).1
    · intro x
      change mk (star x) 0 = star (mk x 0)
      rw [star_mk, neg_zero]
    · intro x y
      change mk (x * y) 0 = mk x 0 * mk y 0
      rw [mk_mul_mk, mul_zero, sub_zero, zero_mul, zero_mul, zero_add]
    · rintro ⟨a,b⟩
      change D (mk a b) = 0 ↔ ∃ x, mk x 0 = mk a b
      rw [hk]
      exact ⟨fun h => ⟨a, by rw [h]⟩, fun ⟨_,h⟩ => (mk_inj.mp h).2.symm⟩
  | succ n ih =>
    obtain ⟨D,hd,hs,f,he,h1,hi,hf,hm,hk⟩ := ih
    refine ⟨doubleLinear D, mapAdd_leibniz D.toAddMonoidHom hd hs, doubleLinear_star D hs,
      doubleLinear f, ?_, ?_, ?_, doubleLinear_star f hf, ?_, ?_⟩
    · rintro ⟨a,b⟩
      change mk (f a) (f b) = quaternionInsertion K (n + 1) (mk a b)
      rw [quaternionInsertion_mk, he, he]
    · rw [one_eq_mk (2 + n), doubleLinear_mk, h1, _root_.map_zero]
      rfl
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      change mk (f a) (f b) = mk (f c) (f d) at h
      obtain ⟨rfl,rfl⟩ := And.intro (hi (mk_inj.mp h).1) (hi (mk_inj.mp h).2)
      rfl
    · rintro ⟨a,b⟩ ⟨c,d⟩
      change doubleLinear f (mk a b * mk c d) = mk (f a) (f b) * mk (f c) (f d)
      rw [mk_mul_mk, doubleLinear_mk, _root_.map_sub, _root_.map_add, hm, hm, hm, hm,
        hf, hf, mk_mul_mk]
    · rintro ⟨a,b⟩
      change mk (D a) (D b) = mk 0 0 ↔ ∃ x, doubleLinear f x = mk a b
      rw [mk_inj, hk, hk]
      constructor
      · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
        exact ⟨mk x y,rfl⟩
      · rintro ⟨⟨x,y⟩,h⟩
        change mk (f x) (f y) = mk a b at h
        exact ⟨⟨x,(mk_inj.mp h).1⟩,⟨y,(mk_inj.mp h).2⟩⟩

end CayleyDickson.Tower
