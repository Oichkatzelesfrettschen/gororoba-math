/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.CompatibleRotation

/-!
# The Eakin–Sathaye decomposition of real tower automorphisms

From the sedenions on, every real automorphism of the Cayley–Dickson tower is a
diagonal lift composed with one element of the dihedral group of order six.
The proof corrects an automorphism by the octonion automorphism of
`compatible_rotation`, reads its coefficient as a power of the order-three
rotation, and inducts through the quaternion insertion: the restriction to the
inserted copy is an automorphism one level down, whose rotation is already known.
The tower doubles by `mk a b * mk c d = mk (a * c - star d * b) (d * a + b * star c)`
(`Tower.mk_mul_mk`), and the dihedral group is Mathlib's `DihedralGroup 3`.
-/

@[expose] public section
noncomputable section
namespace CayleyDickson.Tower.Coordinates
open Symmetry QuaternionPair DihedralGroup

/-! ## The rotation on the coefficient coordinate -/

/-- The order-three rotation, read on the coefficient of a pure octonion block. -/
def turnCoeff (n : ℕ) : Tower ℝ (n + 1) → Tower ℝ (n + 1)
  | ⟨a, b⟩ => mk ((2 : ℝ)⁻¹ • (-a + Real.sqrt 3 • star b))
      ((2 : ℝ)⁻¹ • (-b - Real.sqrt 3 • star a))

theorem turnCoeff_mk {n : ℕ} (a b : Tower ℝ n) :
    turnCoeff n (mk a b) = mk ((2 : ℝ)⁻¹ • (-a + Real.sqrt 3 • star b))
      ((2 : ℝ)⁻¹ • (-b - Real.sqrt 3 • star a)) := rfl

theorem re_tens {z : O} (hz : re 3 z = 0) : ∀ n (c : Tower ℝ n), re (2 + n + 1) (tens n z c) = 0
  | 0, c => by
    change re 3 (base c • z) = 0
    rw [re_smul, hz, mul_zero]
  | n + 1, ⟨a, _⟩ => by exact re_tens hz n a

theorem rotation_tens {n : ℕ} {z : O} (hz : re 3 z = 0) (c : Tower ℝ (n + 1)) :
    Symmetry.rotation (2 + n + 1) (tens (n + 1) z c) = tens (n + 1) z (turnCoeff n c) := by
  obtain ⟨a, b⟩ := c
  change (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk (tens n z a) (tens n z (star b))) =
    mk (tens n z ((2 : ℝ)⁻¹ • (-a + Real.sqrt 3 • star b)))
      (tens n z (star ((2 : ℝ)⁻¹ • (-b - Real.sqrt 3 • star a))))
  rw [orderThree_mk, re_tens hz, re_tens hz, smul_mk]
  simp only [mul_zero, zero_smul, sub_zero, add_zero, zero_sub, star_smul', star_sub, star_neg,
    star_star, tens_smul_right, tens_add_right, tens_sub_right, tens_neg_right]

theorem rotation_pow_tens {n : ℕ} {z : O} (hz : re 3 z = 0) (j : ℕ) (c : Tower ℝ (n + 1)) :
    (Symmetry.rotation (2 + n + 1) ^ j) (tens (n + 1) z c) =
      tens (n + 1) z ((turnCoeff n)^[j] c) := by
  induction j generalizing c with
  | zero => rw [pow_zero, Function.iterate_zero_apply]; rfl
  | succ j ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    change (Symmetry.rotation (2 + n + 1) ^ j)
      (Symmetry.rotation (2 + n + 1) (tens (n + 1) z c)) = _
    rw [rotation_tens hz, ih]

/-! ## The quaternion insertion -/

theorem ins_hom (m : ℕ) : ∃ f : Tower ℝ (2 + m) →ₗ[ℝ] Tower ℝ (2 + m + 1),
    (∀ x, f x = quaternionInsertion ℝ m x) ∧ Function.Injective f ∧
      ∀ x y, f (x * y) = f x * f y := by
  obtain ⟨-, -, -, f, hf, -, hinj, -, hmul, -⟩ := exists_tower_kernel ℝ m
  exact ⟨f, hf, hinj, hmul⟩

/-- The quaternion insertion as a linear map. -/
def insL (m : ℕ) : Tower ℝ (2 + m) →ₗ[ℝ] Tower ℝ (2 + m + 1) := (ins_hom m).choose

theorem insL_apply (m : ℕ) (x : Tower ℝ (2 + m)) : insL m x = quaternionInsertion ℝ m x :=
  (ins_hom m).choose_spec.1 x

theorem insL_one (m : ℕ) : insL m 1 = 1 := by
  rw [insL_apply, (quaternionInsertion_units m).2]

theorem re_ins : ∀ m (x : Tower ℝ (2 + m)),
    re (2 + m + 1) (quaternionInsertion ℝ m x) = re (2 + m) x
  | 0, _ => rfl
  | m + 1, ⟨a, _⟩ => by exact re_ins m a

theorem ins_rotation (m : ℕ) (x : Tower ℝ (2 + m + 1)) :
    quaternionInsertion ℝ (m + 1) (Symmetry.rotation (2 + m) x) =
      Symmetry.rotation (2 + m + 1) (quaternionInsertion ℝ (m + 1) x) := by
  obtain ⟨a, b⟩ := x
  change quaternionInsertion ℝ (m + 1) ((2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk a b)) =
    (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3)
      (mk (quaternionInsertion ℝ m a) (quaternionInsertion ℝ m b))
  rw [orderThree_mk, orderThree_mk, re_ins, re_ins, ← insL_apply (m + 1), _root_.map_smul,
    insL_apply]
  change (2 : ℝ)⁻¹ • mk (quaternionInsertion ℝ m _) (quaternionInsertion ℝ m _) = _
  simp only [← insL_apply m, _root_.map_add, _root_.map_sub, _root_.map_smul, insL_one]

theorem ins_rotation_pow (n j : ℕ) (x : Tower ℝ (2 + n + 2)) :
    quaternionInsertion ℝ (n + 2) ((Symmetry.rotation (2 + n + 1) ^ j) x) =
      (Symmetry.rotation (2 + (n + 1) + 1) ^ j) (quaternionInsertion ℝ (n + 2) x) := by
  induction j generalizing x with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ, pow_succ]
    change quaternionInsertion ℝ (n + 2)
        ((Symmetry.rotation (2 + n + 1) ^ j) (Symmetry.rotation (2 + n + 1) x)) =
      (Symmetry.rotation (2 + (n + 1) + 1) ^ j)
        (Symmetry.rotation (2 + (n + 1) + 1) (quaternionInsertion ℝ (n + 2) x))
    rw [ih]
    congr 1
    exact ins_rotation (n + 1) x

/-- An automorphism that maps the inserted copy into itself restricts to an
automorphism one level down. -/
theorem exists_restrict {m : ℕ} (s : automorphisms (2 + m + 1))
    (h : ∀ x, ∃ y, s.val (quaternionInsertion ℝ m x) = quaternionInsertion ℝ m y) :
    ∃ t : automorphisms (2 + m),
      ∀ x, s.val (quaternionInsertion ℝ m x) = quaternionInsertion ℝ m (t.val x) := by
  obtain ⟨f, hf, hinj, hmul⟩ := ins_hom m
  have h' : ∀ x, ∃ y, s.val (f x) = f y := fun x => by simpa only [hf] using h x
  choose u hu using h'
  have hs : ∀ a b, s.val (a * b) = s.val a * s.val b := s.property
  let l : Tower ℝ (2 + m) →ₗ[ℝ] Tower ℝ (2 + m) :=
    { toFun := u
      map_add' := fun x y => hinj (by simp only [← hu, _root_.map_add])
      map_smul' := fun r x => hinj (by simp only [← hu, _root_.map_smul, RingHom.id_apply]) }
  have li : Function.Injective l := fun x y e => by
    apply hinj
    apply s.val.injective
    rw [hu, hu]
    exact congrArg f e
  have lm : ∀ x y, l (x * y) = l x * l y := fun x y => hinj (by
    change f (u (x * y)) = f (u x * u y)
    simp only [← hu, hmul, hs])
  refine ⟨⟨LinearEquiv.ofInjectiveEndo l li, lm⟩, fun x => ?_⟩
  rw [← hf, ← hf, hu]
  rfl

/-! ## Block membership of a tensor -/

theorem tens_mem_blocks_iff {S : Submodule ℝ O} {z : O} : ∀ n {c : Tower ℝ n}, c ≠ 0 →
    (tens n z c ∈ blocks S n ↔ z ∈ S)
  | 0, c, hc => by
    change base c • z ∈ S ↔ z ∈ S
    exact Submodule.smul_mem_iff S hc
  | n + 1, ⟨a, b⟩, hc => by
    refine ⟨fun h => ?_, fun h => tens_mem_blocks h (n + 1) _⟩
    have h' : tens n z a ∈ blocks S n ∧ tens n z (star b) ∈ blocks S n := h
    by_cases ha : a = 0
    · have hb : star b ≠ 0 := by
        intro h0
        apply hc
        have hb0 : b = 0 := by rw [← star_star b, h0, star_zero]
        rw [ha, hb0]
        rfl
      exact (tens_mem_blocks_iff n hb).mp h'.2
    · exact (tens_mem_blocks_iff n ha).mp h'.1

theorem one_mem_standard : (1 : O) ∈ standard := ⟨1, rfl⟩

/-- An automorphism with a constant nonzero coefficient on the pure octonions
preserves the inserted quaternion copy. -/
theorem map_blocks_standard {m : ℕ} (s : automorphisms (2 + m + 1)) {θ : Tower ℝ m}
    (hθ : θ ≠ 0) (h : ∀ z, re 3 z = 0 → s.val (iota m z) = tens m z θ) :
    (blocks standard m).map s.val.toLinearMap = blocks standard m := by
  obtain ⟨a, b, -, hmap⟩ := exists_map_standard s
  have sub : standard ≤ LinearMap.range (embed a b) := by
    intro z hz
    have hp : z - re 3 z • (1 : O) ∈ standard :=
      Submodule.sub_mem _ hz (Submodule.smul_mem _ _ one_mem_standard)
    have pure : re 3 (z - re 3 z • (1 : O)) = 0 := by
      rw [re_sub, re_smul, re_one, mul_one, sub_self]
    have m1 : s.val (iota m (z - re 3 z • 1)) ∈ blocks (LinearMap.range (embed a b)) m := by
      rw [← hmap]
      exact ⟨_, (mem_blocks_iota _ m).mpr hp, rfl⟩
    rw [h _ pure] at m1
    have m2 := Submodule.add_mem _
      (Submodule.smul_mem _ (re 3 z) (⟨1, embed_one⟩ : (1 : O) ∈ LinearMap.range (embed a b)))
      ((tens_mem_blocks_iff m hθ).mp m1)
    rwa [add_sub_cancel] at m2
  have fr := LinearEquiv.finrank_map_eq s.val (blocks standard m)
  rw [hmap, finrank_blocks, finrank_blocks] at fr
  have e : standard = LinearMap.range (embed a b) :=
    Submodule.eq_of_le_of_finrank_eq sub (Nat.eq_of_mul_eq_mul_left (by positivity) fr).symm
  rw [hmap, ← e]

/-! ## The lower algebra from generators -/

/-- An automorphism preserves the lower algebra once it maps the octonion copy and the
real blocks of the lower algebra into it. -/
theorem preservesLower_of {n : ℕ} (s : automorphisms (2 + n + 2))
    (hi : ∀ z, re 3 z = 0 → ∃ y, s.val (mk (iota n z) 0) = mk y 0)
    (hu : ∀ c : Tower ℝ n, ∃ y, s.val (mk (up n c) 0) = mk y 0) :
    PreservesLower s.val := by
  let P : Tower ℝ (2 + n + 2) → Prop := fun v => ∃ y, v = mk y 0
  have P0 : P 0 := ⟨0, rfl⟩
  have Padd : ∀ v w, P v → P w → P (v + w) := by
    rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
    exact ⟨y + y', by rw [add_mk, add_zero]⟩
  have Psmul : ∀ (r : ℝ) v, P v → P (r • v) := by
    rintro r _ ⟨y, rfl⟩
    exact ⟨r • y, by rw [smul_mk, smul_zero]⟩
  have Pmul : ∀ v w, P v → P w → P (v * w) := by
    rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
    exact ⟨y * y', by simp only [mk_mul_mk, star_zero, mul_zero, zero_mul, sub_zero, add_zero]⟩
  have hm : ∀ a b, s.val (a * b) = s.val a * s.val b := s.property
  have term : ∀ (z : O) (c : Tower ℝ n), P (s.val (mk (tens n z c) 0)) := by
    intro z c
    have dz : z = re 3 z • (1 : O) + (z - re 3 z • 1) := by rw [add_sub_cancel]
    have pz : re 3 (z - re 3 z • (1 : O)) = 0 := by
      rw [re_sub, re_smul, re_one, mul_one, sub_self]
    obtain ⟨c', hc'⟩ := (mem_blocks_one_iff n (tens n 1 c)).mp
      (tens_mem_blocks (Submodule.mem_span_singleton_self 1) n c)
    have split : (mk (tens n z c) 0 : Tower ℝ (2 + n + 2)) =
        re 3 z • mk (up n c') 0 + mk (iota n (z - re 3 z • 1)) 0 * mk (up n c) 0 := by
      rw [mk_mul_mk, smul_mk, add_mk]
      simp only [star_zero, mul_zero, zero_mul, sub_zero, add_zero, smul_zero]
      rw [iota_mul_up pz, hc', ← tens_smul_left, ← tens_add_left, ← dz]
    rw [split, _root_.map_add, _root_.map_smul, hm]
    exact Padd _ _ (Psmul _ _ (hu c')) (Pmul _ _ (hi _ pz) (hu c))
  intro x
  obtain ⟨c, hc⟩ := exists_tens_sum n x
  have hx : (mk x 0 : Tower ℝ (2 + n + 2)) = ∑ i, mk (tens n (e ℝ 3 i) (c i)) 0 := by
    have t := mk_sum Finset.univ (fun i => tens n (e ℝ 3 i) (c i)) (fun _ => (0 : Lvl n))
    rw [Finset.sum_const_zero] at t
    rw [hc, t]
  change P (s.val (mk x 0))
  rw [hx, map_sum]
  exact Finset.sum_induction _ P Padd P0 (fun i _ => term _ _)

/-- The coordinatewise octonion automorphism, typed at the level of the descent statement. -/
def liftUp (g : automorphisms 3) (n : ℕ) : automorphisms (2 + n + 2) := lift g (n + 1)

/-- Removing a diagonal lift leaves the lower algebra test unchanged. -/
theorem left_of_lower {n : ℕ} (σ : automorphisms (2 + n + 2)) (g : automorphisms 3)
    (i : ZMod 3)
    (h : PreservesLower ((symmetry (2 + n) (r i))⁻¹ * ((liftUp g n)⁻¹ * σ)).val) :
    PreservesLower ((symmetry (2 + n) (r i))⁻¹ * σ).val := by
  have key : ((symmetry (2 + n) (r i))⁻¹ * σ).val =
      diagonal (lift g n) * ((symmetry (2 + n) (r i))⁻¹ * ((liftUp g n)⁻¹ * σ)).val := by
    change (action (2 + n) (r i))⁻¹ * σ.val =
      diagonal (lift g n) * ((action (2 + n) (r i))⁻¹ * ((diagonal (lift g n))⁻¹ * σ.val))
    rw [← mul_assoc, (central (lift g n) (r i)).inv_right.eq, mul_assoc, mul_inv_cancel_left]
  intro x
  obtain ⟨y, hy⟩ := h x
  refine ⟨(lift g n).val y, ?_⟩
  rw [key]
  change diagonal (lift g n)
    (((symmetry (2 + n) (r i))⁻¹ * ((liftUp g n)⁻¹ * σ)).val (mk x 0)) = _
  rw [hy, diagonal_mk, _root_.map_zero]

/-! ## The sedenion case -/

private theorem coeffMul_zero (a b : Tower ℝ 0) : coeffMul 0 a b = a * b := rfl

/-- The idempotent unit coefficients at level one are the three cube roots of unity,
reached from `1` by the rotation. -/
theorem base_theta {θ : Tower ℝ 1} (h1 : dot 1 θ θ = 1) (h2 : coeffMul 1 θ θ = θ) :
    ∃ j < 3, θ = (turnCoeff 0)^[j] 1 := by
  obtain ⟨a, b⟩ := θ
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e : mk (coeffMul 0 a a - coeffMul 0 (star b) (star b))
      (star (-coeffMul 0 (star b) a - coeffMul 0 (star b) a)) = mk a b := h2
  have e1 : base a * base a - base b * base b = base a := by
    have t := congrArg base (mk_inj.mp e).1
    simpa only [coeffMul_zero, base_sub, base_mul, base_star] using t
  have e2 : -(base b * base a) - base b * base a = base b := by
    have t := congrArg base (mk_inj.mp e).2
    simpa only [coeffMul_zero, base_sub, base_mul, base_star, base_neg] using t
  have hd : base a * base a + base b * base b = 1 := h1
  have hq : base b * (2 * base a + 1) = 0 := by linear_combination -e2
  rcases mul_eq_zero.mp hq with h | h
  · refine ⟨0, by norm_num, ?_⟩
    have hp : base a = 1 := by linear_combination hd - e1 - 2 * base b * h
    change mk a b = mk 1 0
    rw [base_ext (show base a = base (1 : Tower ℝ 0) by rw [hp, base_one]),
      base_ext (show base b = base (0 : Tower ℝ 0) by rw [h, base_zero])]
  · have hp : base a = -1 / 2 := by linarith
    have hq2 : (base b + Real.sqrt 3 / 2) * (base b - Real.sqrt 3 / 2) = 0 := by
      linear_combination -e1 + (base a - 3 / 2) * hp - hs / 4
    rcases mul_eq_zero.mp hq2 with h' | h'
    · refine ⟨1, by norm_num, ?_⟩
      change mk a b = turnCoeff 0 (mk 1 0)
      rw [turnCoeff_mk]
      refine mk_inj.mpr ⟨base_ext ?_, base_ext ?_⟩ <;>
        simp only [base_smul, base_add, base_sub, base_neg, base_star, base_one, base_zero]
      · linear_combination hp
      · linear_combination h'
    · refine ⟨2, by norm_num, ?_⟩
      change mk a b = turnCoeff 0 (turnCoeff 0 (mk 1 0))
      rw [turnCoeff_mk, turnCoeff_mk]
      refine mk_inj.mpr ⟨base_ext ?_, base_ext ?_⟩ <;>
        simp only [base_smul, base_add, base_sub, base_neg, base_star, base_one, base_zero]
      · linear_combination hp + hs / 4
      · linear_combination h'

theorem left_base (σ : automorphisms (2 + 0 + 2)) :
    ∃ i : ZMod 3, PreservesLower ((symmetry (2 + 0) (r i))⁻¹ * σ).val := by
  obtain ⟨g, θ, hθ, hμ, hσ⟩ := compatible_rotation (n := 1) σ
  obtain ⟨j, hj, rfl⟩ := base_theta hθ hμ
  have hv : ((j : ZMod 3)).val = j := ZMod.val_cast_of_lt hj
  refine ⟨(j : ZMod 3), left_of_lower σ g _
    (preservesLower_of _ (fun z hz => ⟨z, ?_⟩) (fun c => ⟨up 0 c, ?_⟩))⟩
  · change (Symmetry.rotation (2 + 0 + 1) ^ (j : ZMod 3).val).symm
      ((lift g 1).val.symm (σ.val (iota 1 z))) = mk z 0
    rw [hv, hσ z hz, LinearEquiv.symm_apply_apply, ← rotation_pow_tens hz,
      LinearEquiv.symm_apply_apply, tens_one_right]
    rfl
  · have e : (mk (up 0 c) 0 : Tower ℝ (2 + 0 + 2)) = base c • (1 : Tower ℝ (2 + 0 + 2)) := by
      change mk (base c • (1 : O)) 0 = base c • mk (1 : O) 0
      rw [smul_mk, smul_zero]
    rw [e, _root_.map_smul, preserves_one]

/-! ## Induction through the quaternion insertion -/

private theorem mk_ins {n : ℕ} (w : Tower ℝ (2 + (n + 1))) :
    (mk (quaternionInsertion ℝ (n + 1) w) 0 : Tower ℝ (2 + (n + 1) + 2)) =
      quaternionInsertion ℝ (n + 2) (mk w 0) := by
  change _ = mk (quaternionInsertion ℝ (n + 1) w) (quaternionInsertion ℝ (n + 1) 0)
  rw [(quaternionInsertion_units (n + 1)).1]

private theorem rotation_inv (k j : ℕ) (y : Tower ℝ (k + 1)) :
    (Symmetry.rotation k ^ j).symm y = (Symmetry.rotation k ^ (j * 2)) y := by
  have e : (Symmetry.rotation k ^ j)⁻¹ = Symmetry.rotation k ^ (j * 2) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show j + j * 2 = 3 * j by ring, pow_mul, rotation_cube, one_pow]
  change ((Symmetry.rotation k ^ j)⁻¹) y = _
  rw [e]

theorem left_step {n : ℕ}
    (ih : ∀ τ : automorphisms (2 + n + 2), ∃ i : ZMod 3,
      PreservesLower ((symmetry (2 + n) (r i))⁻¹ * τ).val)
    (σ : automorphisms (2 + (n + 1) + 2)) :
    ∃ i : ZMod 3, PreservesLower ((symmetry (2 + (n + 1)) (r i))⁻¹ * σ).val := by
  obtain ⟨g, θ, hθ, -, hσ⟩ := compatible_rotation (n := n + 2) σ
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [dot_zero_left] at hθ
    exact zero_ne_one hθ
  let σ0 : automorphisms (2 + (n + 1) + 2) := (liftUp g (n + 1))⁻¹ * σ
  let σ1 : automorphisms (2 + (n + 2) + 1) := σ0
  have h1 : ∀ z, re 3 z = 0 → σ1.val (iota (n + 2) z) = tens (n + 2) z θ := by
    intro z hz
    change (lift g (n + 2)).val.symm (σ.val (iota (n + 2) z)) = _
    rw [hσ z hz, LinearEquiv.symm_apply_apply]
  have hmap := map_blocks_standard σ1 hθ0 h1
  have hQ : ∀ x, ∃ y, σ1.val (quaternionInsertion ℝ (n + 2) x) =
      quaternionInsertion ℝ (n + 2) y := by
    intro x
    have hx : σ1.val (quaternionInsertion ℝ (n + 2) x) ∈ blocks standard (n + 2) := by
      rw [← hmap]
      exact ⟨_, (mem_blocks_standard _ _).mpr ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := (mem_blocks_standard _ _).mp hx
    exact ⟨y, hy.symm⟩
  obtain ⟨τ, hτ⟩ := exists_restrict σ1 hQ
  obtain ⟨i, hi⟩ := ih τ
  refine ⟨i, left_of_lower σ g i ?_⟩
  have inter : ∀ x, quaternionInsertion ℝ (n + 2) ((Symmetry.rotation (2 + n + 1) ^ i.val).symm x) =
      (Symmetry.rotation (2 + (n + 1) + 1) ^ i.val).symm (quaternionInsertion ℝ (n + 2) x) := by
    intro x
    apply (Symmetry.rotation (2 + (n + 1) + 1) ^ i.val).injective
    rw [LinearEquiv.apply_symm_apply, ← ins_rotation_pow, LinearEquiv.apply_symm_apply]
  have hlow : ∀ x, ∃ y, ((symmetry (2 + (n + 1)) (r i))⁻¹ * σ0).val
      (quaternionInsertion ℝ (n + 2) (mk x 0)) = mk (quaternionInsertion ℝ (n + 1) y) 0 := by
    intro x
    obtain ⟨y, hy⟩ := hi x
    refine ⟨y, ?_⟩
    change (Symmetry.rotation (2 + (n + 1) + 1) ^ i.val).symm
      (σ1.val (quaternionInsertion ℝ (n + 2) (mk x 0))) = _
    rw [hτ, ← inter]
    change quaternionInsertion ℝ (n + 2) (((symmetry (2 + n) (r i))⁻¹ * τ).val (mk x 0)) = _
    rw [hy, mk_ins]
  obtain ⟨⟨a₂, b₂⟩, hθ₂⟩ : ∃ t, t = (turnCoeff (n + 1))^[i.val * 2] θ := ⟨_, rfl⟩
  have hσ2 : ∀ z, re 3 z = 0 →
      ((symmetry (2 + (n + 1)) (r i))⁻¹ * σ0).val (iota (n + 2) z) =
        mk (tens (n + 1) z a₂) (tens (n + 1) z (star b₂)) := by
    intro z hz
    change (Symmetry.rotation (2 + (n + 1) + 1) ^ i.val).symm (σ1.val (iota (n + 2) z)) = _
    rw [h1 z hz, rotation_inv, rotation_pow_tens hz, ← hθ₂]
    rfl
  -- the second half of the corrected coefficient vanishes
  let z₁ : O := mk (e ℝ 2 1#2) 0
  have pz₁ : re 3 z₁ = 0 := by
    change re 2 (e ℝ 2 1#2) = 0
    rw [← dot_one_right, ← e_zero (R := ℝ) 2, dot_e_e]
    exact ite_eq_right (by decide)
  have nz₁ : z₁ ≠ 0 := by
    intro h
    have h' : e ℝ 2 1#2 = 0 := (mk_inj.mp (h.trans (zero_eq_mk 2))).1
    have d := dot_e_e (R := ℝ) 2 1#2 1#2
    rw [h', dot_zero_left, ite_eq_left rfl] at d
    exact zero_ne_one d
  obtain ⟨w₁, hw₁⟩ := (mem_blocks_standard (n + 1) (iota (n + 1) z₁)).mp
    ((mem_blocks_iota z₁ (n + 1)).mpr ⟨e ℝ 2 1#2, rfl⟩)
  obtain ⟨y₁, hy₁⟩ := hlow w₁
  have hb₂ : b₂ = 0 := by
    have t := hσ2 z₁ pz₁
    rw [show iota (n + 2) z₁ = mk (iota (n + 1) z₁) 0 from rfl, ← hw₁, mk_ins, hy₁] at t
    have t2 := (mk_inj.mp t).2
    have hs : star b₂ = 0 := tens_injective nz₁ (n + 1) (by rw [← t2, tens_zero_right])
    rw [← star_star b₂, hs, star_zero]
  apply preservesLower_of
  · intro z hz
    refine ⟨tens (n + 1) z a₂, ?_⟩
    rw [show (mk (iota (n + 1) z) 0 : Tower ℝ (2 + (n + 1) + 2)) = iota (n + 2) z from rfl,
      hσ2 z hz, hb₂, star_zero, tens_zero_right]
  · intro c
    obtain ⟨w, hw⟩ := (mem_blocks_standard (n + 1) (up (n + 1) c)).mp
      (up_mem_blocks one_mem_standard (n + 1) c)
    obtain ⟨y, hy⟩ := hlow w
    exact ⟨quaternionInsertion ℝ (n + 1) y, by rw [← hw, mk_ins, hy]⟩

/-- **Left correction.** From the sedenions on, one of the three rotations, applied on the
left, corrects every automorphism to one that preserves the lower algebra. The proof inducts
from `left_base` through `left_step`. -/
theorem left_form : ∀ n (σ : automorphisms (2 + n + 2)), ∃ i : ZMod 3,
    PreservesLower ((symmetry (2 + n) (r i))⁻¹ * σ).val
  | 0, σ => left_base σ
  | n + 1, σ => left_step (left_form n) σ

/-! ## The decomposition -/

/-- A rotation that leaves the lower algebra on the left places an automorphism in the
image of `product`. -/
theorem mem_range_of_left {k : ℕ} (hk : 2 ≤ k) (f : automorphisms (k + 2)) (i : ZMod 3)
    (h : PreservesLower ((symmetry k (r i))⁻¹ * f).val) : f ∈ Set.range (product k) := by
  let d := (symmetry k (r i))⁻¹ * f
  have hD : d.val = (action k (r i))⁻¹ * f.val := rfl
  rcases unit_sign (k := k + 1) (by omega) d with e | e
  · obtain ⟨u, hu⟩ := (diagonal_iff d).mpr ⟨h, e⟩
    refine ⟨(u, r i), Subtype.ext ?_⟩
    change diagonal u * action k (r i) = f.val
    rw [(central u (r i)).eq, ← hu, hD, mul_inv_cancel_left]
  · let d' := d * symmetry k (sr 0)
    have hm : ∀ a b, (symmetry k (sr 0)).val (mk a b) = mk a (-b) := by
      intro a b
      change mirror (k + 1) ((Symmetry.rotation (k + 1) ^ (0 : ZMod 3).val) (mk a b)) = _
      rw [ZMod.val_zero, pow_zero]
      rfl
    have hl : PreservesLower d'.val := by
      intro x
      obtain ⟨y, hy⟩ := h x
      refine ⟨y, ?_⟩
      change d.val ((symmetry k (sr 0)).val (mk x 0)) = _
      rw [hm, neg_zero]
      exact hy
    have hu1 : d'.val (mk 0 1) = mk 0 1 := by
      change d.val ((symmetry k (sr 0)).val (mk 0 1)) = _
      rw [hm, show mk (0 : Tower ℝ (k + 1)) (-1) = -mk 0 1 by rw [neg_mk, neg_zero],
        _root_.map_neg, e, neg_neg]
    obtain ⟨u, hu⟩ := (diagonal_iff d').mpr ⟨hl, hu1⟩
    have MM : action k (sr 0) * action k (sr 0) = 1 := by
      rw [← _root_.map_mul, sr_mul_self, _root_.map_one]
    have hd' : d'.val = d.val * action k (sr 0) := rfl
    refine ⟨(u, r i * sr 0), Subtype.ext ?_⟩
    change diagonal u * action k (r i * sr 0) = f.val
    calc diagonal u * action k (r i * sr 0)
        = action k (r i) * (diagonal u * action k (sr 0)) := by
          rw [_root_.map_mul, ← mul_assoc, (central u (r i)).eq, mul_assoc]
      _ = action k (r i) * (d.val * action k (sr 0) * action k (sr 0)) := by
          rw [← hu, hd']
      _ = f.val := by
          rw [mul_assoc d.val, MM, mul_one, hD, mul_inv_cancel_left]

/-- **Eakin–Sathaye.** From level four on, `product` is surjective. -/
theorem product_surjective {k : ℕ} (hk : 2 ≤ k) : Function.Surjective (product k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  intro f
  obtain ⟨i, hi⟩ := left_form n f
  exact mem_range_of_left hk f i hi

/-- From the sedenions on, one of the three rotations, applied on the right, corrects
every automorphism to one that preserves the lower algebra. -/
theorem exists_rotation_preservesLower {k : ℕ} (hk : 2 ≤ k) (f : automorphisms (k + 2)) :
    ∃ i : ZMod 3, PreservesLower (f * (symmetry k (r i))⁻¹).val :=
  (rotation_range hk f).mp (product_surjective hk f)

/-- The automorphism group at level `k + 2` is the direct product of the group one level
down with the dihedral group of order six. -/
def productEquiv (k : ℕ) (hk : 2 ≤ k) :
    (automorphisms (k + 1) × DihedralGroup 3) ≃* automorphisms (k + 2) :=
  MulEquiv.ofBijective (product k) ⟨product_injective k, product_surjective hk⟩

theorem productEquiv_apply (k : ℕ) (hk : 2 ≤ k) (p : automorphisms (k + 1) × DihedralGroup 3) :
    productEquiv k hk p = product k p := rfl

/-- Appending one factor to a finite power of a group. -/
def snocEquiv (G : Type*) [Group G] (n : ℕ) : (Fin n → G) × G ≃* (Fin (n + 1) → G) where
  toFun p := Fin.snoc (α := fun _ => G) p.1 p.2
  invFun f := (fun i => f (Fin.castSucc i), f (Fin.last n))
  left_inv p := by
    obtain ⟨f, x⟩ := p
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  map_mul' p q := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Prod.snd_mul, Pi.mul_apply]
    · simp only [Fin.snoc_castSucc, Prod.fst_mul, Pi.mul_apply]

/-- **Iterated decomposition.** The real automorphisms of level `3 + n` are the octonion
automorphisms times one dihedral factor of order six for each doubling past the octonions. -/
def towerEquiv : (n : ℕ) →
    automorphisms (2 + n + 1) ≃* (automorphisms 3 × (Fin n → DihedralGroup 3))
  | 0 => MulEquiv.prodUnique.symm
  | n + 1 => ((productEquiv (2 + n) (by omega)).symm.trans
      ((towerEquiv n).prodCongr (MulEquiv.refl _))).trans
      (MulEquiv.prodAssoc.trans ((MulEquiv.refl _).prodCongr (snocEquiv _ n)))

/-! ## The symmetric group on three letters -/

/-- The dihedral group of order six acts on `ZMod 3`: `r i` translates by `i`,
and `sr i` sends `x` to `-x - i`. -/
def dihedralPerm : DihedralGroup 3 →* Equiv.Perm (ZMod 3) where
  toFun
    | r i => Equiv.addRight i
    | sr i => (Equiv.neg (ZMod 3)).trans (Equiv.addRight (-i))
  map_one' := by
    ext x
    change x + 0 = x
    rw [add_zero]
  map_mul' := by
    rintro (i | i) (j | j) <;> ext x
    · change x + (i + j) = x + j + i
      ring
    · change -x + -(j - i) = -x + -j + i
      ring
    · change -x + -(i + j) = -(x + j) + -i
      ring
    · change x + (j - i) = -(-x + -j) + -i
      ring

theorem dihedralPerm_injective : Function.Injective dihedralPerm := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h
  · have t := DFunLike.congr_fun h 0
    change 0 + i = 0 at t
    rw [zero_add] at t
    rw [t, r_zero]
  · exfalso
    have t0 := DFunLike.congr_fun h 0
    have t1 := DFunLike.congr_fun h 1
    change -0 + -i = 0 at t0
    change -1 + -i = 1 at t1
    rw [neg_zero, zero_add, neg_eq_zero] at t0
    rw [t0, neg_zero, add_zero] at t1
    revert t1
    decide

/-- The dihedral group of order six is the symmetric group on three letters. -/
def symmetricEquiv : DihedralGroup 3 ≃* Equiv.Perm (ZMod 3) :=
  MulEquiv.ofBijective dihedralPerm ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨dihedralPerm_injective, by rw [DihedralGroup.card, Fintype.card_perm, ZMod.card]; decide⟩)

/-- **Iterated decomposition with symmetric groups.** The real automorphisms of level
`3 + n` are the octonion automorphisms times one symmetric group on three letters for
each doubling past the octonions. -/
def towerPermEquiv (n : ℕ) :
    automorphisms (2 + n + 1) ≃* (automorphisms 3 × (Fin n → Equiv.Perm (ZMod 3))) :=
  (towerEquiv n).trans
    ((MulEquiv.refl _).prodCongr (MulEquiv.piCongrRight fun _ => symmetricEquiv))

/-- **Sedenion automorphisms.** The real automorphisms of the sedenions are the octonion
automorphisms times the symmetric group on three letters. -/
theorem sedenion_automorphisms :
    Nonempty (automorphisms 4 ≃* (automorphisms 3 × Equiv.Perm (ZMod 3))) :=
  ⟨(towerPermEquiv 1).trans ((MulEquiv.refl _).prodCongr (MulEquiv.funUnique (Fin 1) _))⟩

end CayleyDickson.Tower.Coordinates
