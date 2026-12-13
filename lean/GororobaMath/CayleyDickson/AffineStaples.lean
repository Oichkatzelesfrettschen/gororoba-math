/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Artin

/-!
# Affine lag profiles in the Cayley-Dickson tower

A new lag bit adds a multiple of the common step to the second half.
The two halves stay in the previous associative span. Its double satisfies
the alternative laws even when the ambient level does not.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

private def halves (Q : Submodule R (Tower R k)) : Submodule R (Tower R (k + 1)) where
  carrier := {x | CayleyDickson.re (A := Tower R k) x ∈ Q ∧
    CayleyDickson.im (A := Tower R k) x ∈ Q}
  zero_mem' := ⟨Q.zero_mem, Q.zero_mem⟩
  add_mem' h g := ⟨Q.add_mem h.1 g.1, Q.add_mem h.2 g.2⟩
  smul_mem' r _ h := ⟨Q.smul_mem r h.1, Q.smul_mem r h.2⟩

private theorem conjMem {Q : Submodule R (Tower R k)} (h : (1 : Tower R k) ∈ Q)
    {x : Tower R k} (hx : x ∈ Q) : star x ∈ Q := by
  rw [star_eq_smul_one_sub]
  exact sub_mem (Q.smul_mem _ h) hx

private theorem doubleLeft {Q : Submodule R (Tower R k)} (h : (1 : Tower R k) ∈ Q)
    (assoc : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a * b * c = a * (b * c))
    (x y : Tower R (k + 1)) (hx : x ∈ halves Q) (hy : y ∈ halves Q) :
    associator x x y = 0 := by
  suffices z : associator (star x) x y = 0 by
    rw [star_eq_smul_one_sub, associator_sub_left, associator_smul_left,
      associator_one_left, smul_zero, zero_sub, neg_eq_zero] at z
    exact z
  change CayleyDickson (Tower R k) at x y
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  change a ∈ Q ∧ b ∈ Q at hx
  change c ∈ Q ∧ d ∈ Q at hy
  have ha := conjMem h hx.1
  have hb := conjMem h hx.2
  have hc := conjMem h hy.1
  have hd := conjMem h hy.2
  unfold associator
  apply sub_eq_zero.mpr
  change star (CayleyDickson.mk a b) * ⟨a, b⟩ * ⟨c, d⟩ =
    star (CayleyDickson.mk a b) * (CayleyDickson.mk a b * ⟨c, d⟩)
  rw [CayleyDickson.star_mul_self]
  apply CayleyDickson.ext
  · simp only [mul_re, mul_im, star_re, star_im, star_add, star_mul, star_star,
      mul_zero, sub_zero, mul_sub, mul_neg, sub_neg_eq_add, add_mul]
    rw [assoc _ ha _ hx.1 _ hy.1, assoc _ ha _ hd _ hx.2, assoc _ hy.1 _ hb _ hx.2,
      (mul_star_eq_dot k b).2, smul_mul_assoc', mul_smul_comm', one_mul, mul_one]
    abel
  · simp only [mul_re, mul_im, star_re, star_im, star_sub, star_mul, star_star,
      zero_mul, add_zero, mul_sub, neg_mul, mul_add, add_mul]
    rw [assoc _ hy.2 _ hx.1 _ ha, assoc _ hx.2 _ hc _ ha,
      ← assoc _ hx.2 _ hb _ hy.2, (mul_star_eq_dot k a).1, (mul_star_eq_dot k a).2,
      (mul_star_eq_dot k b).1, (mul_star_eq_dot k b).2, smul_mul_assoc',
      mul_smul_comm', mul_smul_comm', one_mul, mul_one]
    abel

private structure Closed (Q : Submodule R (Tower R k)) : Prop where
  unit : (1 : Tower R k) ∈ Q
  prod : ∀ {x y : Tower R k}, x ∈ Q → y ∈ Q → x * y ∈ Q

private def AssocOn (Q : Submodule R (Tower R k)) :=
  ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, x * y * z = x * (y * z)

private theorem doubleClosed {Q : Submodule R (Tower R k)} (h : Closed Q) :
    Closed (halves Q) where
  unit := ⟨h.unit, Q.zero_mem⟩
  prod := by
    intro x y hx hy
    change CayleyDickson (Tower R k) at x y
    change x.re ∈ Q ∧ x.im ∈ Q at hx
    change y.re ∈ Q ∧ y.im ∈ Q at hy
    exact ⟨sub_mem (h.prod hx.1 hy.1) (h.prod (conjMem h.unit hy.2) hx.2),
      add_mem (h.prod hy.2 hx.1) (h.prod hx.2 (conjMem h.unit hy.1))⟩

private theorem localArtin {P : Submodule R (Tower R k)} (p : Closed P)
    (left : ∀ x ∈ P, ∀ y ∈ P, associator x x y = 0)
    {a b : Tower R k} (ma : a ∈ P) (mb : b ∈ P) :
    Closed (twoGenSpan a b) ∧ AssocOn (twoGenSpan a b) := by
  have right : ∀ x ∈ P, ∀ y ∈ P, associator x y y = 0 := by
    intro x hx y hy
    have t := left _ (conjMem p.unit hy) _ (conjMem p.unit hx)
    rw [associator_star_eq_neg_star_rev, neg_eq_zero, star_eq_zero] at t
    exact t
  have sw : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, associator x y z = -associator y x z := by
    intro x hx y hy z hz
    have e := left _ (add_mem hx hy) _ hz
    rw [associator_add_left, associator_add_mid, associator_add_mid,
      left _ hx _ hz, left _ hy _ hz, zero_add, add_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  have sr : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, associator x y z = -associator x z y := by
    intro x hx y hy z hz
    have e := right _ hx _ (add_mem hy hz)
    rw [associator_add_mid, associator_add_right, associator_add_right,
      right _ hx _ hy, right _ hx _ hz, zero_add, add_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  have flex : ∀ x ∈ P, ∀ y ∈ P, associator x y x = 0 := by
    intro x hx y hy
    rw [sw _ hx _ hy _ hx, right _ hy _ hx, neg_zero]
  have la := fun x hx y hy => (sub_eq_zero.mp (left x hx y hy)).symm
  have ra := fun x hx y hy => sub_eq_zero.mp (right x hx y hy)
  have mab := p.prod ma mb
  have h2 : associator a (a * b) b = 0 := by
    unfold associator
    rw [la _ ma _ mb, ra _ (p.prod ma ma) _ mb, ra _ ma _ mb, la _ ma _ (p.prod mb mb)]
    exact sub_self _
  have h1 : associator a b (a * b) = 0 := by rw [sr _ ma _ mb _ mab, h2, neg_zero]
  have h3 : associator b a (a * b) = 0 := by rw [sw _ mb _ ma _ mab, h1, neg_zero]
  have h4 : associator b (a * b) a = 0 := by rw [sr _ mb _ mab _ ma, h3, neg_zero]
  have h5 : associator (a * b) b a = 0 := by rw [sw _ mab _ mb _ ma, h4, neg_zero]
  have h6 : associator (a * b) a b = 0 := by rw [sr _ mab _ ma _ mb, h5, neg_zero]
  constructor
  · refine ⟨Submodule.subset_span (by simp), ?_⟩
    intro x y hx hy
    have h1 : (1 : Tower R k) ∈ twoGenSpan a b := Submodule.subset_span (by simp)
    have ha : a ∈ twoGenSpan a b := Submodule.subset_span (by simp)
    have hb : b ∈ twoGenSpan a b := Submodule.subset_span (by simp)
    have hab : a * b ∈ twoGenSpan a b := Submodule.subset_span (by simp)
    have hSQ : oneStepSpan a b ≤ twoGenSpan a b := by
      refine Submodule.span_le.2 fun z hz => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact h1
      · exact ha
      · exact hb
    have hS1 : (1 : Tower R k) ∈ oneStepSpan a b := Submodule.subset_span (by simp)
    have haS : a ∈ oneStepSpan a b := Submodule.subset_span (by simp)
    have hbS : b ∈ oneStepSpan a b := Submodule.subset_span (by simp)
    have hsq : ∀ z ∈ oneStepSpan a b, z * z ∈ oneStepSpan a b := fun z hz => mul_self_mem hS1 hz
    have hs : (a + b) * (a + b) - a * a - b * b ∈ oneStepSpan a b :=
      sub_mem (sub_mem (hsq _ (add_mem haS hbS)) (hsq a haS)) (hsq b hbS)
    have hba_eq : b * a = ((a + b) * (a + b) - a * a - b * b) - a * b := by
      simp only [add_mul, mul_add]
      abel
    have hba : b * a ∈ twoGenSpan a b := by
      rw [hba_eq]
      exact sub_mem (hSQ hs) hab
    have hSb : ∀ z ∈ oneStepSpan a b, z * b ∈ twoGenSpan a b := fun z hz =>
      mul_right_mem_span (T := {1, a, b}) (fun u hu => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl
        · rw [one_mul]; exact hb
        · exact hab
        · exact hSQ (hsq _ hbS)) hz
    have haS' : ∀ z ∈ oneStepSpan a b, a * z ∈ twoGenSpan a b := fun z hz =>
      mul_left_mem_span (T := {1, a, b}) (fun u hu => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl
        · rw [mul_one]; exact ha
        · exact hSQ (hsq _ haS)
        · exact hab) hz
    have hbb : (a * b) * b ∈ twoGenSpan a b := by
      rw [ra _ ma _ mb]
      exact haS' _ (hsq _ hbS)
    have haab : a * (a * b) ∈ twoGenSpan a b := by
      rw [la _ ma _ mb]
      exact hSb _ (hsq _ haS)
    refine mul_mem_span_of_basis (T := {1, a, b, a * b}) ?_ hx hy
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;> rw [hu, hv]
    · rw [one_mul]; exact h1
    · rw [one_mul]; exact ha
    · rw [one_mul]; exact hb
    · rw [one_mul]; exact hab
    · rw [mul_one]; exact ha
    · exact mul_self_mem h1 ha
    · exact hab
    · exact haab
    · rw [mul_one]; exact hb
    · exact hba
    · exact mul_self_mem h1 hb
    · rw [← sub_eq_zero.mp (flex _ mb _ ma), hba_eq, sub_mul]
      exact sub_mem (hSb _ hs) hbb
    · rw [mul_one]; exact hab
    · rw [sub_eq_zero.mp (flex _ ma _ mb), hba_eq, mul_sub]
      exact sub_mem (haS' _ hs) haab
    · exact hbb
    · exact mul_self_mem h1 hab
  · intro x hx y hy z hz
    apply sub_eq_zero.mp
    change associator x y z = 0
    refine associator_eq_zero_of_span ?_ hx hy hz
    intro u hu v hv w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hw
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
      rcases hw with hw | hw | hw | hw <;> rw [hu, hv, hw] <;>
      simp [h1, h2, h3, h4, h5, h6, left a ma b mb, left a ma a ma, left a ma _ mab,
        left b mb a ma, left b mb b mb, left b mb _ mab, left _ mab a ma,
        left _ mab b mb, left _ mab _ mab, right a ma b mb, right a ma _ mab,
        right b mb a ma, right b mb _ mab, right _ mab a ma, right _ mab b mb,
        flex a ma b mb, flex a ma _ mab, flex b mb a ma, flex b mb _ mab,
        flex _ mab a ma, flex _ mab b mb]

/-- The lag leaves are x + (offset + sum of the selected bit weights) times w,
with the coefficient applied only to w. The step has w at every leaf. -/
def affinePair (x w : Tower R 2) (offset : R) :
    (n : ℕ) → (Fin n → R) → Tower R (2 + n) × Tower R (2 + n)
  | 0, _ => (x + offset • w, w)
  | n + 1, c =>
    let t := affinePair x w offset n (fun j => c j.castSucc)
    (mk t.1 (t.1 + c (Fin.last n) • t.2), mk t.2 t.2)

/-- Follow lag bits from the highest doubling down to the quaternion block. -/
def lagBlock : (n : ℕ) → (Fin n → Bool) → Tower R (2 + n) → Tower R 2
  | 0, _, v => v
  | n + 1, bits, v =>
    let pair : CayleyDickson (Tower R (2 + n)) := v
    lagBlock n (fun j => bits j.castSucc)
      (if bits (Fin.last n) then pair.im else pair.re)

omit [TrivialStar R] in
private theorem lagBlock_add_smul (n : ℕ) (bits : Fin n → Bool)
    (v w : Tower R (2 + n)) (a : R) :
    lagBlock n bits (v + a • w) = lagBlock n bits v + a • lagBlock n bits w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change CayleyDickson (Tower R (2 + n)) at v w
    simp only [lagBlock]
    split
    · exact ih _ v.im w.im
    · exact ih _ v.re w.re

omit [TrivialStar R] in
/-- Each lag selects exactly the coefficients of its set bits. -/
theorem affinePair_blocks (x w : Tower R 2) (offset : R) (n : ℕ) (c : Fin n → R)
    (bits : Fin n → Bool) :
    let t := affinePair x w offset n c
    lagBlock n bits t.1 = x + (offset + ∑ i, if bits i then c i else 0) • w ∧
      lagBlock n bits t.2 = w := by
  induction n with
  | zero => simp [affinePair, lagBlock]
  | succ n ih =>
    have h := ih (fun j => c j.castSucc) (fun j => bits j.castSucc)
    simp only [affinePair, lagBlock, Fin.sum_univ_castSucc]
    cases hb : bits (Fin.last n) <;>
      simp [mk, lagBlock_add_smul, h.1, h.2, ← add_assoc, add_smul]

private theorem affineInduction (x w : Tower R 2) (offset : R) (n : ℕ) (c : Fin n → R) :
    let t := affinePair x w offset n c
    Closed (twoGenSpan t.1 t.2) ∧ AssocOn (twoGenSpan t.1 t.2) := by
  induction n with
  | zero =>
    exact localArtin (P := ⊤) ⟨Submodule.mem_top, fun _ _ => Submodule.mem_top⟩
      (fun u _ v _ => sub_eq_zero.mpr (mul_assoc_two u u v)) Submodule.mem_top Submodule.mem_top
  | succ n ih =>
    let t := affinePair x w offset n (fun j => c j.castSucc)
    let Q := twoGenSpan t.1 t.2
    have h : Closed Q ∧ AssocOn Q := ih (fun j => c j.castSucc)
    have ha : t.1 ∈ Q := Submodule.subset_span (by simp)
    have hb : t.2 ∈ Q := Submodule.subset_span (by simp)
    apply localArtin (doubleClosed h.1) (fun u hu v hv => doubleLeft h.1.unit h.2 u v hu hv)
    · exact ⟨ha, add_mem ha (Q.smul_mem _ hb)⟩
    · exact ⟨hb, hb⟩

/-- The unital span of 1, V, step and V times step is closed and associative. -/
theorem affineSpan (x w : Tower R 2) (offset : R) (n : ℕ) (c : Fin n → R) :
    let t := affinePair x w offset n c
    let Q := twoGenSpan t.1 t.2
    (1 : Tower R (2 + n)) ∈ Q ∧ (∀ u ∈ Q, ∀ v ∈ Q, u * v ∈ Q) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, ∀ z ∈ Q, u * v * z = u * (v * z) := by
  have h := affineInduction x w offset n c
  exact ⟨h.1.unit, fun _ hu _ hv => h.1.prod hu hv, h.2⟩

/-- Three consecutive staples of a linear four-channel signal associate at every level. -/
theorem affineTrend (x w : Tower R 2) (offset : R) (n : ℕ) (c : Fin n → R) :
    let t := affinePair x w offset n c
    associator t.1 (t.1 + t.2) (t.1 + (2 : R) • t.2) = 0 := by
  let t := affinePair x w offset n c
  let Q := twoGenSpan t.1 t.2
  have ha : t.1 ∈ Q := Submodule.subset_span (by simp)
  have hb : t.2 ∈ Q := Submodule.subset_span (by simp)
  exact sub_eq_zero.mpr ((affineSpan x w offset n c).2.2 _ ha _ (add_mem ha hb)
    _ (add_mem ha (Q.smul_mem _ hb)))

end CayleyDickson.Tower
