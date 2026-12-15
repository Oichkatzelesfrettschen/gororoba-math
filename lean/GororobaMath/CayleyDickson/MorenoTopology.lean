/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.MaximalTopology
public import GororobaMath.CayleyDickson.QuaternionPlane

/-! # Normalized sedenion zero products and octonion automorphisms

Moreno, Corollary 2.14. Keep both factors of the zero product.
The third generator is the first octonion of the annihilating partner.
-/

@[expose] public section
noncomputable section
namespace CayleyDickson.Tower.ComplexAxis.Moreno
open QuaternionPair

abbrev O := Tower ℝ 3
abbrev H := Tower ℝ 2
variable {a b c : O}

private theorem conj_embed (h : QuaternionPair a b) (u : H) :
    star (embed a b u) = embed a b (star u) := by
  have t : re 3 (embed a b u) = re 2 u := by
    rw [← dot_one_right, show (1 : O) = axis a b 0 from rfl, h.coordinate]
    rw [← dot_one_right, ← e_zero (R := ℝ) 2, dot_eq_sum_repr]
    simp only [repr_e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  rw [star_eq_smul_one_sub, star_eq_smul_one_sub, t, _root_.map_sub, _root_.map_smul, embed_one]

private theorem through (h : QuaternionPair a b) (hc : c ∈ perp a b) (u : H) :
    c * embed a b u = embed a b (star u) * c := by
  have r : re 3 c = 0 := by rw [← dot_one_right, ← embed_one (a := a) (b := b)]; exact hc 1
  have p : re 3 (c * embed a b u) = 0 := by
    rw [re_mul_of_re_eq_zero_left r, hc u, neg_zero]
  have t := star_eq_neg_of_re_eq_zero p
  rw [star_mul, star_eq_neg_of_re_eq_zero r, mul_neg, neg_inj, conj_embed h] at t
  exact t.symm

private theorem mixed (h : QuaternionPair a b) (hc : c ∈ perp a b) (u v : H) :
    embed a b u * c * embed a b v = embed a b (u * star v) * c := by
  have t := associator_add_swap_right_of_le_three (le_refl 3) (embed a b u) c (embed a b v)
  unfold associator at t
  rw [through h hc, ← add_sub_add_comm] at t
  rw [← mul_add, ← add_mul, ← _root_.map_add, star_add_self, _root_.map_smul, embed_one,
    smul_mul_assoc', one_mul, mul_smul_comm'] at t
  rw [h.embed_mul, star_eq_smul_one_sub, _root_.map_sub, _root_.map_smul, embed_one,
    mul_sub, mul_smul_comm', mul_one, sub_mul, smul_mul_assoc']
  exact eq_sub_of_add_eq (sub_eq_zero.mp t)

private theorem mixed' (h : QuaternionPair a b) (hc : c ∈ perp a b) (u v : H) :
    embed a b u * (embed a b v * c) = embed a b (v * u) * c := by
  have hv := (h.perp_stable (u := embed a b v) ⟨v,rfl⟩ hc).1
  rw [← star_star u, ← through h hv (star u), mixed h hc, star_star]

private theorem both (h : QuaternionPair a b) (hc : c ∈ perp a b) (n : dot 3 c c = 1)
    (u v : H) : embed a b u * c * (embed a b v * c) = -embed a b (star v * u) := by
  have r : re 3 c = 0 := by rw [← dot_one_right, ← embed_one (a := a) (b := b)]; exact hc 1
  rw [← star_star u, ← through h hc (star u), moufang_middle_three, ← h.embed_mul,
    ← star_star (star u * v), ← through h hc, left_alternative_three,
    mul_self_eq_neg_smul_of_re_eq_zero r,
    n, one_smul, neg_mul, one_mul, star_mul, star_star]

def extend (a b c : O) (z : O) : O :=
  embed a b (reHalf ℝ 2 z) + embed a b (imHalf ℝ 2 z) * c

theorem extend_mul (h : QuaternionPair a b) (hc : c ∈ perp a b) (n : dot 3 c c = 1)
    (x y : O) : extend a b c (x * y) = extend a b c x * extend a b c y := by
  rw [eq_mk_reHalf_imHalf x, eq_mk_reHalf_imHalf y, mk_mul_mk]
  simp only [extend, reHalf_mk, imHalf_mk, _root_.map_sub, _root_.map_add,
    add_mul, mul_add, mixed h hc, mixed' h hc, both h hc n, h.embed_mul]
  abel

abbrev Pairs := {p : (O × O) × O × O //
  dot 3 p.1.1 p.1.1 = 1 ∧ dot 3 p.1.2 p.1.2 = 1 ∧
  dot 3 p.2.1 p.2.1 = 1 ∧ dot 3 p.2.2 p.2.2 = 1 ∧
  mk p.1.1 p.1.2 * mk p.2.1 p.2.2 = 0}

/-- Real octonion automorphisms with the topology of pointwise convergence. -/
abbrev AutO := {f : O → O //
  Function.Bijective f ∧ f 1 = 1 ∧ (∀ x y, f (x+y) = f x + f y) ∧
  (∀ (r : ℝ) x, f (r • x) = r • f x) ∧ ∀ x y, f (x * y) = f x * f y}

private theorem unit_ne {x : O} (h : dot 3 x x = 1) : x ≠ 0 := by
  rintro rfl
  rw [dot_zero_left] at h
  exact zero_ne_one h

theorem pair_data (p : Pairs) :
    QuaternionPair p.val.1.1 p.val.1.2 ∧ p.val.2.1 ∈ perp p.val.1.1 p.val.1.2 ∧
    p.val.2.2 = -(p.val.1.2 * p.val.2.1 * p.val.1.1) := by
  rcases p with ⟨⟨⟨a,b⟩,c,d⟩, na, nb, nc, _, z⟩
  change mk a b * mk c d = 0 at z
  have ne (x y : O) (n : dot 3 x x = 1) : mk x y ≠ 0 := by
    intro e
    exact unit_ne n (congrArg (reHalf ℝ 3) e)
  obtain ⟨ra,rb,o,_⟩ := criterion_of_mk_mul_mk_eq_zero mul_self_nonneg
    (ne a b na) (ne c d nc) z
  refine ⟨⟨ra,rb,na,nb,o,?_,?_⟩,?_⟩
  · change a * (a * b) = -b
    rw [left_alternative_three, mul_self_eq_neg_smul_of_re_eq_zero ra, na, one_smul,
      neg_mul, one_mul]
  · change a * b * b = -a
    rw [right_alternative_three, mul_self_eq_neg_smul_of_re_eq_zero rb, nb, one_smul,
      mul_neg, mul_one]
  · change c ∈ perp a b ∧ d = -(b*c*a)
    change mk c d ∈ LinearMap.ker (mulLeft ℝ 4 (mk a b)) at z
    rw [ker_mulLeft_mk_eq_range_kvecMap (by norm_num) ra rb o na nb one_ne_zero] at z
    obtain ⟨t, ht⟩ := z
    rw [kvecMap_apply, kvec, one_smul, mk_inj] at ht
    obtain ⟨rfl,rfl⟩ := ht
    refine ⟨mem_perp.mpr (fun i => ?_),rfl⟩
    have all : ∀ j : BitVec 2, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases all i with rfl|rfl|rfl|rfl <;>
      simp [axis, dot_one_right, re_associator, dot_associator_left,
        dot_associator_mid, dot_associator_mul]

theorem mono (L : O →ₗ[ℝ] O) (one : L 1 = 1)
    (mul : ∀ x y, L (x * y) = L x * L y) : Function.Injective L := by
  intro x y eq
  have z : L (x-y) = 0 := by rw [_root_.map_sub, eq, sub_self]
  have r := mul (x-y) (star (x-y))
  rw [(mul_star_eq_dot _ _).1, _root_.map_smul, one, z, zero_mul] at r
  have g := congrArg (fun t => dot 3 t 1) r
  rw [dot_smul_left, dot_one_right, re_one, mul_one, dot_zero_left] at g
  exact sub_eq_zero.mp (eq_zero_of_dot_self_eq_zero mul_self_nonneg g)

set_option maxHeartbeats 300000 in
-- Lean 4.35.0 measures 223837 heartbeats for the nested linear map and its projections.
def forward (p : Pairs) : AutO := by
  let a := p.val.1.1
  let b := p.val.1.2
  let c := p.val.2.1
  let L : O →ₗ[ℝ] O :=
    { toFun := extend a b c
      map_add' := by intros; simp only [extend, _root_.map_add, add_mul]; abel
      map_smul' := by intros; simp only [extend, _root_.map_smul, smul_mul_assoc',
        RingHom.id_apply, smul_add] }
  have one : L 1 = 1 := by
    change embed a b 1 + embed a b 0 * c = 1
    rw [embed_one, _root_.map_zero, zero_mul, add_zero]
  have mul (x y) : L (x * y) = L x * L y :=
    extend_mul (pair_data p).1 (pair_data p).2.1 p.property.2.2.1 x y
  have i := mono L one mul
  exact ⟨L, ⟨i, LinearMap.injective_iff_surjective.mp i⟩, one, L.map_add, L.map_smul, mul⟩

def A : O := mk (e ℝ 2 1#2) 0
def B : O := mk (e ℝ 2 2#2) 0
def C : O := mk 0 1
def D : O := -(B*C*A)

theorem standard : A*A = -1 ∧ B*B = -1 ∧ C*C = -1 ∧ D*D = -1 ∧
    A*C + D*B = 0 ∧ D*A - B*C = 0 := by
  have sa : star (e ℝ 2 1#2) = -e ℝ 2 1#2 := by
    apply star_eq_neg_of_re_eq_zero
    rw [← dot_one_right, ← e_zero (R := ℝ) 2, dot_e_e]; simp
  have sb : star (e ℝ 2 2#2) = -e ℝ 2 2#2 := by
    apply star_eq_neg_of_re_eq_zero
    rw [← dot_one_right, ← e_zero (R := ℝ) 2, dot_e_e]; simp
  have sc : star (e ℝ 2 3#2) = -e ℝ 2 3#2 := by
    apply star_eq_neg_of_re_eq_zero
    rw [← dot_one_right, ← e_zero (R := ℝ) 2, dot_e_e]; simp
  have d : D = mk 0 (-e ℝ 2 3#2) := by
    simp [D,B,C,A,mk_mul_mk,sa,e_mul_e,negSign,BitVec.msb,neg_mk]
  simp [d,A,B,C,mk_mul_mk,sa,sb,sc,e_mul_e,negSign,BitVec.msb,
    mk_add_mk,neg_mk,zero_eq_mk (R := ℝ) 2,one_eq_mk (R := ℝ) 2]

def linear (f : AutO) : O →ₗ[ℝ] O where
  toFun := f.val
  map_add' := f.property.2.2.1
  map_smul' := f.property.2.2.2.1

theorem image_unit (f : AutO) {x : O} (h : x * x = -1) :
    dot 3 (linear f x) (linear f x) = 1 ∧ star (linear f x) = -linear f x := by
  let y := linear f x
  have p : y*y = -1 := by
    rw [show y*y = linear f (x * x) from (f.property.2.2.2.2 x x).symm, h,
      _root_.map_neg, show linear f 1 = 1 from f.property.2.1]
  have q := dot_mul_self_of_le_three (le_refl 3) y y
  rw [p, dot_neg_left, dot_neg_right, neg_neg, dot_one_right, re_one] at q
  have r : dot 3 y y = 1 := by nlinarith [dot_self_nonneg mul_self_nonneg 3 y]
  refine ⟨r,sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_le_three mul_self_nonneg
    (le_refl 3) (unit_ne r) ?_)⟩
  change y * (star y - -y) = 0
  rw [mul_sub, (mul_star_eq_dot _ _).1, r, one_smul, mul_neg, p, neg_neg, sub_self]

theorem linear_mul (f : AutO) (x y : O) :
    linear f (x * y) = linear f x * linear f y := f.property.2.2.2.2 x y

def back (f : AutO) : Pairs := by
  obtain ⟨a,b,c,d,l,r⟩ := standard
  refine ⟨((linear f A, linear f B),linear f C,linear f D),
    (image_unit f a).1,(image_unit f b).1,(image_unit f c).1,(image_unit f d).1,?_⟩
  change mk (linear f A) (linear f B) * mk (linear f C) (linear f D) = 0
  rw [mk_mul_mk, (image_unit f d).2, (image_unit f c).2, neg_mul, mul_neg,
    sub_neg_eq_add, ← sub_eq_add_neg, ← linear_mul, ← linear_mul, ← linear_mul,
    ← linear_mul, ← _root_.map_add, ← _root_.map_sub, l, r, _root_.map_zero]
  rfl

theorem back_forward (p : Pairs) : back (forward p) = p := by
  have e := (pair_data (back (forward p))).2.2
  have t := (pair_data p).2.2
  have i : (back (forward p)).val.1.1 = p.val.1.1 := by
    change extend p.val.1.1 p.val.1.2 p.val.2.1 A = _
    simp [extend,A,reHalf_mk,imHalf_mk,embed_e,axis]
  have j : (back (forward p)).val.1.2 = p.val.1.2 := by
    change extend p.val.1.1 p.val.1.2 p.val.2.1 B = _
    simp [extend,B,reHalf_mk,imHalf_mk,embed_e,axis]
  have k : (back (forward p)).val.2.1 = p.val.2.1 := by
    change extend p.val.1.1 p.val.1.2 p.val.2.1 C = _
    simp [extend,C,reHalf_mk,imHalf_mk,embed_one]
  rw [i,j,k,← t] at e
  exact Subtype.ext (Prod.ext (Prod.ext i j) (Prod.ext k e))

def lower : H →ₗ[ℝ] O where
  toFun x := mk x 0
  map_add' := by intros; simp [mk_add_mk]
  map_smul' := by intros; simp [smul_mk]

theorem lower_image (f : AutO) (x : H) :
    embed (linear f A) (linear f B) x = linear f (lower x) := by
  suffices e : embed (linear f A) (linear f B) = (linear f).comp lower by
    rw [e]; rfl
  apply (basis ℝ 2).ext
  intro i
  rw [basis_apply, embed_e, LinearMap.comp_apply]
  have all : ∀ j : BitVec 2, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases all i with rfl|rfl|rfl|rfl
  · change (1 : O) = linear f (mk (e ℝ 2 0#2) 0)
    rw [e_zero]; exact f.property.2.1.symm
  · rfl
  · rfl
  · change linear f A * linear f B = linear f (mk (e ℝ 2 3#2) 0)
    rw [← linear_mul]
    simp [A,B,mk_mul_mk,e_mul_e,negSign,BitVec.msb]

theorem forward_back (f : AutO) : forward (back f) = f := by
  apply Subtype.ext
  funext x
  change extend (linear f A) (linear f B) (linear f C) x = linear f x
  rw [extend, lower_image, lower_image, ← linear_mul, ← _root_.map_add]
  congr 1
  simp only [lower, Nat.reduceAdd, LinearMap.coe_mk, AddHom.coe_mk, C, mk_mul_mk, mul_zero,
    star_one, sub_self, one_mul, star_zero, add_zero, mk_add_mk, zero_add]
  rfl

private theorem product_cont {X : Type} [TopologicalSpace X] {u v : X → O}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => u x * v x) :=
  (IsModuleTopology.continuous_bilinear_of_finite_left
    ({ toFun := mulLeft ℝ 3
       map_add' := by intros; ext; simp [add_mul]
       map_smul' := by intros; ext; simp [smul_mul_assoc'] } : O →ₗ[ℝ] O →ₗ[ℝ] O)).comp
      (hu.prodMk hv)

private theorem plane_cont (x : H) :
    Continuous (fun p : Pairs => embed p.val.1.1 p.val.1.2 x) := by
  rw [← (basis ℝ 2).sum_repr x]
  simp only [map_sum, _root_.map_smul, basis_apply, embed_e]
  apply continuous_finsetSum
  intro i _
  refine (continuous_const (y := (basis ℝ 2).repr x i)).smul
    (g := fun p : Pairs => axis p.val.1.1 p.val.1.2 i) ?_
  unfold axis
  split_ifs
  · exact continuous_const
  · exact continuous_subtype_val.fst.fst
  · exact continuous_subtype_val.fst.snd
  · exact product_cont continuous_subtype_val.fst.fst continuous_subtype_val.fst.snd

def morenoHomeo : Pairs ≃ₜ AutO where
  toFun := forward
  invFun := back
  left_inv := back_forward
  right_inv := forward_back
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    exact (plane_cont (reHalf ℝ 2 x)).add (product_cont
      (plane_cont (imHalf ℝ 2 x)) continuous_subtype_val.snd.fst)
  continuous_invFun := by
    have ev (x : O) : Continuous (fun f : AutO => linear f x) :=
      (continuous_apply x).comp continuous_subtype_val
    exact ((ev A |>.prodMk (ev B)).prodMk ((ev C).prodMk (ev D))).subtype_mk _

/-- Opposite annihilating partners give distinct automorphisms over the same first factor. -/
theorem forget_partner :
    ∃ p q : Pairs, p.val.1 = q.val.1 ∧ morenoHomeo p ≠ morenoHomeo q := by
  let idAut : AutO := ⟨id, Function.bijective_id, rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  let p := back idAut
  obtain ⟨a,b,c,d,z⟩ := p.property
  let q : Pairs := ⟨(p.val.1,-p.val.2.1,-p.val.2.2),a,b,by
    change dot 3 (-p.val.2.1) (-p.val.2.1) = 1 ∧
      dot 3 (-p.val.2.2) (-p.val.2.2) = 1 ∧
      mk p.val.1.1 p.val.1.2 * mk (-p.val.2.1) (-p.val.2.2) = 0
    rw [dot_neg_left, dot_neg_right, neg_neg, c, dot_neg_left, dot_neg_right,
      neg_neg, d, ← neg_mk, mul_neg, z, neg_zero]
    exact ⟨rfl,rfl,rfl⟩⟩
  refine ⟨p,q,rfl,fun e => ?_⟩
  have t : p.val.2.1 = -p.val.2.1 :=
    congrArg (fun u : Pairs => u.val.2.1) (morenoHomeo.injective e)
  have r := congrArg (fun x => dot 3 x p.val.2.1) t
  rw [dot_neg_left, c] at r
  norm_num at r

/-- Unit sedenion factors force squared norm one half in all four octonion entries. -/
theorem unit_entries {a b c d : O}
    (u : dot 4 (mk a b) (mk a b) = 1) (v : dot 4 (mk c d) (mk c d) = 1)
    (h : mk a b * mk c d = 0) :
    dot 3 a a = 1 / 2 ∧ dot 3 b b = 1 / 2 ∧ dot 3 c c = 1 / 2 ∧ dot 3 d d = 1 / 2 := by
  have ne (x : Tower ℝ 4) (n : dot 4 x x = 1) : x ≠ 0 := by
    intro e
    rw [e, dot_zero_left] at n
    exact zero_ne_one n
  obtain ⟨_,_,_,ab,_⟩ := criterion_of_mk_mul_mk_eq_zero mul_self_nonneg (ne _ u) (ne _ v) h
  obtain ⟨_,_,_,cd,_⟩ := criterion_of_mk_mul_mk_eq_zero mul_self_nonneg (ne _ v) (ne _ u)
    (mul_eq_zero_rev mul_self_nonneg h)
  rw [dot_mk] at u v
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end CayleyDickson.Tower.ComplexAxis.Moreno
