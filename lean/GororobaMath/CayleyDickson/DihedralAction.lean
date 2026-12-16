/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OrderThree
public import GororobaMath.CayleyDickson.Kaplansky
public import GororobaMath.CayleyDickson.ScalarMutation
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Real rotations and reflections at one doubling

The normalization removes the factors of two in the multiplication
and reflection laws. The action is faithful as soon as the lower
algebra has a nonzero imaginary axis.
-/

@[expose] public section
noncomputable section
namespace CayleyDickson.Tower.Symmetry

variable {k : ℕ}

abbrev GroupAt (k : ℕ) := Tower ℝ k ≃ₗ[ℝ] Tower ℝ k

private theorem root : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

def turn (k : ℕ) : Tower ℝ (k + 1) →ₗ[ℝ] Tower ℝ (k + 1) where
  toFun x := (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) x
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk (a+c) (b+d)) =
      (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk a b) +
      (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk c d)
    rw [← smul_add]
    congr 1
    simp only [orderThree_mk, re_add, add_mk, mk_inj, smul_add, mul_add, add_smul]
    constructor <;> abel
  map_smul' := by
    rintro t ⟨a,b⟩
    change (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (t • mk a b) =
      t • (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk a b)
    rw [smul_comm t]
    congr 1
    simp only [smul_mk, orderThree_mk, re_smul, smul_add, smul_sub, smul_smul, mk_inj]
    constructor <;> module

theorem cube (x : Tower ℝ (k + 1)) : turn k (turn k (turn k x)) = x := by
  have e (y : Tower ℝ (k + 1)) : turn k y = (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) y := rfl
  rw [e x, _root_.map_smul, _root_.map_smul, e (orderThree _ x), _root_.map_smul, e,
    orderThree_cube _ root,
    smul_smul, smul_smul, smul_smul]
  norm_num

def rotation (k : ℕ) : GroupAt (k + 1) :=
  LinearEquiv.ofLinearMap (turn k) ((turn k).comp (turn k))
    (by ext x; exact cube x) (by ext x; exact cube x)

def mirror (k : ℕ) : GroupAt (k + 1) where
  toFun := reflectPair
  invFun := reflectPair
  left_inv := by rintro ⟨x,y⟩; change mk x (- -y) = mk x y; rw [neg_neg]
  right_inv := by rintro ⟨x,y⟩; change mk x (- -y) = mk x y; rw [neg_neg]
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change mk (a+c) (-(b+d)) = mk (a+c) (-b + -d)
    rw [neg_add]
  map_smul' := by
    rintro t ⟨a,b⟩
    change mk (t • a) (-(t • b)) = mk (t • a) (t • -b)
    rw [smul_neg]

theorem rotation_mul (x y : Tower ℝ (k + 1)) :
    rotation k (x * y) = rotation k x * rotation k y := by
  change (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (x*y) =
    ((2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) x) * ((2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) y)
  rw [smul_mul_assoc', mul_smul_comm', orderThree_mul_succ _ root, smul_smul, smul_smul]
  norm_num

theorem mirror_mul (x y : Tower ℝ (k + 1)) :
    mirror k (x * y) = mirror k x * mirror k y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change reflectPair (mk a b * mk c d) = reflectPair (mk a b) * reflectPair (mk c d)
  simp [reflectPair_mk, mk_mul_mk, add_comm]

theorem rotation_cube (k : ℕ) : rotation k ^ 3 = 1 := by
  ext x
  rw [pow_succ, pow_two]
  exact cube x

theorem mirror_sq (k : ℕ) : mirror k ^ 2 = 1 := by
  ext x
  rw [pow_two]
  exact (mirror k).left_inv x

theorem reflect (k : ℕ) : mirror k * rotation k = rotation k ^ 2 * mirror k := by
  ext x
  rw [pow_two]
  change mirror k ((2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) x) =
    turn k ((2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (reflectPair x))
  rw [_root_.map_smul, _root_.map_smul]
  change (2 : ℝ)⁻¹ • reflectPair (orderThree (Real.sqrt 3) x) =
    (2 : ℝ)⁻¹ • (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (orderThree (Real.sqrt 3) (reflectPair x))
  rw [← orderThree_reflect _ root, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem rotation_ne (k : ℕ) : rotation (k + 1) ≠ 1 := by
  intro h
  have e := DFunLike.congr_fun h (mk (mk (0 : Tower ℝ k) 1) 0)
  change (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk (mk (0 : Tower ℝ k) 1) 0) =
    mk (mk (0 : Tower ℝ k) 1) 0 at e
  simp only [orderThree_mk, re_mk, re_zero, mul_zero, zero_smul, zero_sub, smul_zero,
    add_zero, sub_zero, sub_self, smul_mk, smul_neg, mk_inj, neg_eq_zero] at e
  have z := (mk_inj.mp (show mk (0 : Tower ℝ k) ((2 : ℝ)⁻¹ • Real.sqrt 3 • (1 : Tower ℝ k))
    = mk 0 0 from e.2)).2
  have t := congrArg (re k) z
  simp [re_smul, re_one, re_zero] at t

def rot (k : ℕ) (i : ZMod 3) := rotation (k + 1) ^ i.val

private theorem add_rot (k : ℕ) (i j : ZMod 3) :
    rot k (i+j) = rot k i * rot k j := by
  have ho : orderOf (rotation (k + 1)) = 3 :=
    orderOf_eq_prime (rotation_cube _) (rotation_ne k)
  unfold rot
  rw [ZMod.val_add, ← pow_add]
  simpa only [ho] using pow_mod_orderOf (rotation (k + 1)) (i.val+j.val)

private theorem commute_rot (k : ℕ) (i : ZMod 3) :
    rot k i * mirror (k + 1) = mirror (k + 1) * rot k (-i) := by
  have h := reflect (k + 1)
  have e : rotation (k + 1) * mirror (k + 1) = mirror (k + 1) * rotation (k + 1) ^ 2 := by
    rw [pow_two, ← mul_assoc, h, mul_assoc, h, ← mul_assoc, ← pow_add,
      show 2+2 = 3+1 by decide, pow_succ, rotation_cube, one_mul]
  fin_cases i <;> norm_num [rot] <;> first | exact one_mul _ | exact e | exact h.symm

open DihedralGroup

def action (k : ℕ) : DihedralGroup 3 →* GroupAt (k + 2) where
  toFun
    | r i => rot k i
    | sr i => mirror (k + 1) * rot k i
  map_one' := by change rotation (k + 1) ^ (0 : ℕ) = 1; rw [pow_zero]
  map_mul' := by
    rintro (i|i) (j|j)
    · exact add_rot k i j
    · change mirror _ * rot k (j-i) = rot k i * (mirror _ * rot k j)
      rw [sub_eq_neg_add, add_rot, ← mul_assoc (rot k i), commute_rot, mul_assoc]
    · change mirror _ * rot k (i+j) = mirror _ * rot k i * rot k j
      rw [add_rot, mul_assoc]
    · change rot k (j-i) = mirror _ * rot k i * (mirror _ * rot k j)
      rw [sub_eq_neg_add, add_rot, mul_assoc, ← mul_assoc (rot k i), commute_rot,
        mul_assoc, ← mul_assoc, ← pow_two, mirror_sq, one_mul]

theorem faithful (k : ℕ) : Function.Injective (action k) := by
  have hr (i : ZMod 3) (h : action k (r i) = 1) : i = 0 := by
    have d := orderOf_dvd_iff_pow_eq_one.mpr (show rotation (k + 1) ^ i.val = 1 from h)
    rw [orderOf_eq_prime (rotation_cube _) (rotation_ne k)] at d
    apply ZMod.val_injective; exact (Nat.eq_zero_of_dvd_of_lt d i.val_lt)
  rw [injective_iff_map_eq_one]
  rintro (i|i) h
  · rw [hr i h, r_zero]
  · have e : sr i * r 1 = r (-1) * sr i := by rw [sr_mul_r, r_mul_sr, sub_neg_eq_add]
    have t := congrArg (action k) e
    rw [_root_.map_mul, _root_.map_mul, h, one_mul, mul_one] at t
    have u : action k (r (1+1)) = 1 := by
      rw [← r_mul_r, _root_.map_mul]
      exact (congrArg (fun x => x * action k (r 1)) t).trans (by
        rw [← _root_.map_mul, r_mul_r, neg_add_cancel, r_zero, _root_.map_one])
    exact absurd (hr _ u) (by decide)

private theorem rot_mul (k : ℕ) (i : ZMod 3) (x y : Tower ℝ (k + 2)) :
    rot k i (x*y) = rot k i x * rot k i y := by
  unfold rot
  induction i.val with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    exact (congrArg (rotation (k + 1)) ih).trans (rotation_mul _ _)

theorem action_mul (k : ℕ) (g : DihedralGroup 3) (x y : Tower ℝ (k + 2)) :
    action k g (x*y) = action k g x * action k g y := by
  cases g with
  | r i => exact rot_mul k i x y
  | sr i => exact (congrArg (mirror (k + 1)) (rot_mul k i x y)).trans (mirror_mul _ _)

/-- Multiplicative linear equivalences require no associativity hypothesis. -/
def automorphisms (k : ℕ) : Subgroup (GroupAt k) where
  carrier := {f | ∀ x y, f (x*y) = f x * f y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg x y
    exact (congrArg f (hg x y)).trans (hf _ _)
  inv_mem' := by
    intro f hf x y
    change f.symm (x*y) = f.symm x * f.symm y
    apply f.injective
    rw [hf, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

/-- Conjugating twice left multiplication preserves its trace, which equals
`2 ^ (k + 1)` times the real part. -/
theorem preserves_re (f : automorphisms k) (x : Tower ℝ k) :
    re k (f.val x) = re k x := by
  have e : mutLeft 1 (f.val x) = f.val.conj (mutLeft 1 x) := by
    ext y
    change mutMul 1 (f.val x) y = f.val (mutMul 1 x (f.val.symm y))
    rw [mutMul_one, mutMul_one, _root_.map_smul, f.property x _, LinearEquiv.apply_symm_apply]
  have h := trace_mutLeft 1 (f.val x)
  rw [e, LinearMap.trace_conj', trace_mutLeft] at h
  exact (mul_left_cancel₀ (by positivity) h).symm

theorem preserves_one (f : automorphisms k) : f.val 1 = 1 := by
  have h := f.property 1 (f.val.symm 1)
  rw [one_mul, LinearEquiv.apply_symm_apply, mul_one] at h
  exact h.symm

def diagonal (f : automorphisms k) : GroupAt (k + 1) :=
  let e : Tower ℝ (k + 1) ≃ₗ[ℝ] Tower ℝ k × Tower ℝ k := linearEquivProd (Tower ℝ k) ℝ
  (e.trans (f.val.prodCongr f.val)).trans e.symm

theorem diagonal_mk (f : automorphisms k) (a b : Tower ℝ k) :
    diagonal f (mk a b) = mk (f.val a) (f.val b) := rfl

theorem diagonal_mul (f : automorphisms k) : diagonal f ∈ automorphisms (k + 1) := by
  have hs (a : Tower ℝ k) : f.val (star a) = star (f.val a) := by
    rw [star_eq_smul_one_sub, star_eq_smul_one_sub, _root_.map_sub, _root_.map_smul,
      preserves_re, preserves_one]
  have hm := show ∀ x y, f.val (x*y) = f.val x * f.val y from f.property
  rintro ⟨a,b⟩ ⟨c,d⟩
  change diagonal f (mk a b * mk c d) = diagonal f (mk a b) * diagonal f (mk c d)
  simp only [mk_mul_mk, diagonal_mk, _root_.map_sub, _root_.map_add, hm, hs]

theorem central (f : automorphisms (k + 1)) (g : DihedralGroup 3) :
    Commute (diagonal f) (action k g) := by
  have h : Commute (diagonal f) (rotation (k + 1)) := by
    change diagonal f * rotation (k + 1) = rotation (k + 1) * diagonal f
    ext ⟨a,b⟩
    change diagonal f ((2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk a b)) =
      (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (diagonal f (mk a b))
    simp only [_root_.map_smul, diagonal_mk, orderThree_mk, _root_.map_add,
      _root_.map_sub, preserves_one, preserves_re]
  have m : Commute (diagonal f) (mirror (k + 1)) := by
    change diagonal f * mirror (k + 1) = mirror (k + 1) * diagonal f
    ext ⟨a,b⟩
    change mk (f.val a) (f.val (-b)) = mk (f.val a) (-f.val b)
    rw [_root_.map_neg]
  cases g with
  | r i => exact h.pow_right i.val
  | sr i => exact m.mul_right (h.pow_right i.val)

def product (k : ℕ) : (automorphisms (k + 1) × DihedralGroup 3) →* automorphisms (k + 2) where
  toFun p := ⟨diagonal p.1 * action k p.2,
    (automorphisms _).mul_mem (diagonal_mul p.1) (action_mul k p.2)⟩
  map_one' := by
    apply Subtype.ext
    change diagonal (1 : automorphisms (k + 1)) * action k 1 = 1
    rw [_root_.map_one, mul_one]
    rfl
  map_mul' := by
    rintro ⟨f,g⟩ ⟨u,v⟩
    apply Subtype.ext
    change diagonal (f*u) * action k (g*v) =
      diagonal f * action k g * (diagonal u * action k v)
    have e : diagonal (f*u) = diagonal f * diagonal u := rfl
    rw [e, _root_.map_mul, mul_assoc, ← mul_assoc (diagonal u), (central u g).eq,
      mul_assoc, mul_assoc]

private theorem center_trivial (g : DihedralGroup 3) (h : ∀ a, g * a = a * g) : g = 1 := by
  have t : ∀ b : DihedralGroup 3, b * r 1 = r 1 * b → b * sr 0 = sr 0 * b → b = 1 := by
    decide
  exact t g (h _) (h _)

/-- Every diagonal lift commutes with the six-element action. A common
element belongs to the center of the action, which is trivial. -/
theorem product_injective (k : ℕ) : Function.Injective (product k) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨f,g⟩ h
  have e : diagonal f * action k g = 1 := congrArg Subtype.val h
  have hg : g = 1 := by
    apply center_trivial
    intro a
    apply faithful k
    rw [_root_.map_mul, _root_.map_mul, show action k g = (diagonal f)⁻¹ from
      eq_inv_of_mul_eq_one_right e, (central f a).inv_left.eq]
  rw [hg, _root_.map_one, mul_one] at e
  have hf : f = 1 := by
    apply Subtype.ext
    ext x
    have t := DFunLike.congr_fun e (mk x 0)
    rw [diagonal_mk] at t
    exact (mk_inj.mp t).1
  rw [hf, hg]
  rfl

end CayleyDickson.Tower.Symmetry
