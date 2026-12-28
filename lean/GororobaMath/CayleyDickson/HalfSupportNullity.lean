/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramEigenspaceQuaternion

/-!
# Nullity divisible by 8 for elements supported on two quarters

Convention: `Tower ℝ k` carries the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`, `N(a)` is
the dimension of the kernel of left multiplication by `a`, and `Tower.dot` is the coordinate inner
product. Level `k + 2` is read as four copies of level `k`.

Let `p` be pure at level `k`. The kernel of `((p, 0), (r, 0))` or `((p, 0), (0, s))` at level
`k + 2` splits into two halves.

- For `((p, 0), (r, 0))` with `r` pure, one half is the kernel of `(p, r)` at level `k + 1`: the
  pairs with `u p = r d` and `d p = -(r u)`. The other half is the same system with `r` on the
  right, `c p = d r` and `d p = -(c r)`. Where `u` and `d` are orthogonal to `1` and `r`, they
  anticommute with `r`, and `(u, d) ↦ (u, -d)` carries one system to the other. On both sides the
  real parts vanish by themselves when `|p| ≠ |r|` or `⟨p, r⟩ ≠ 0`, so two linear conditions are
  left and the dimensions differ by at most `2`. From level `1` on, both are divisible by `4`, up
  to the one unknown half, so they are equal.
- For `((p, 0), (0, s))` the two halves are copies of one system, `p c = star s d` and
  `d p = s c`. For pure `s = r` it is compared with `p c = -(r d)`, `p d = -(r c)`, which splits
  into the kernels of `p + r` and `p - r`. When `|p| ≠ |r|` one condition `⟨d, p⟩ = 0` is left on
  each side, so the dimensions differ by at most `1`; one is even and the other divisible by `4`,
  so they are equal. For `s = t` real and nonzero it is compared with `p c = t d`,
  `p d = -(t c)`, a copy of the eigenspace of `x ↦ star p (p x)` at `t ^ 2`; for
  `|p| ^ 2 ≠ t ^ 2` the two systems coincide.

For a basis unit in place of `r`, `s` this is statement 12 of
`docs/evidence/a5-kernel-branching/README.md` of gororoba-quantum. That `r` is a basis unit is not
used in the three values: only `|r|` and `⟨p, r⟩` enter.

## Main results

* `Tower.finrank_ker_mulLeft_low_low`: `N((p, 0), (r, 0)) = 2 N(p, r)` for pure `p` and `r` with
  `|p| ≠ |r|` or `⟨p, r⟩ ≠ 0`.
* `Tower.finrank_ker_mulLeft_low_high`: `N((p, 0), (0, r)) = 2 (N(p + r) + N(p - r))` for pure
  `p` and `r` with `|p| ≠ |r|`.
* `Tower.finrank_ker_mulLeft_low_unit`: `N((p, 0), (0, t)) = 2 dim {x | star p (p x) = t ^ 2 x}`
  for pure `p` and real `t ≠ 0` with `|p| ^ 2 ≠ t ^ 2`.
* `Tower.eight_dvd_finrank_ker_mulLeft_low_e`: `8` divides `N((p, 0), e_i)` for pure `p` with
  `|p| ≠ 1` and every basis unit `e_i`.

All four hold at every level `k`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Module

variable {k : ℕ}

/-- If a linear injection `φ` carries the part of `S` on which `f` vanishes into `T`, then
`dim S ≤ dim T + dim W`, `W` the target of `f`. -/
theorem finrank_le_finrank_add_of_ker {E W : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (S T : Submodule ℝ E) (φ : E →ₗ[ℝ] E) (hφ : Function.Injective φ) (f : E →ₗ[ℝ] W)
    (h : ∀ x ∈ S, f x = 0 → φ x ∈ T) : finrank ℝ S ≤ finrank ℝ T + finrank ℝ W := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have h2 : finrank ℝ (LinearMap.range (f.domRestrict S)) ≤ finrank ℝ W := Submodule.finrank_le _
  let g : LinearMap.ker (f.domRestrict S) →ₗ[ℝ] T :=
    (φ ∘ₗ S.subtype ∘ₗ (LinearMap.ker (f.domRestrict S)).subtype).codRestrict T
      fun x => h x.1.1 x.1.2 x.2
  have hg : Function.Injective g := fun x y hxy =>
    Subtype.ext (Subtype.ext (hφ (congrArg Subtype.val hxy)))
  have h3 := LinearMap.finrank_le_finrank_of_injective hg
  omega

/-- A pure `u` anticommutes with every pure `z` orthogonal to it. -/
theorem mul_eq_neg_mul_of_orthogonal {u z : Tower ℝ k} (hu : star u = -u) (hz : re k z = 0)
    (huz : dot k z u = 0) : u * z = -(z * u) := by
  have h := mul_add_mul_of_star_eq_neg (star_eq_neg_of_re_eq_zero hz) hu
  rw [huz, mul_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_right h

/-- For pure `p` and `r`, `⟨x, r p⟩ = -⟨x, p r⟩ - 2 ⟨p, r⟩ Re x`. -/
theorem dot_mul_swap {p r : Tower ℝ k} (hp : star p = -p) (hr : star r = -r) (x : Tower ℝ k) :
    dot k x (r * p) = -dot k x (p * r) - 2 * dot k p r * re k x := by
  have h := congrArg (dot k x) (mul_add_mul_of_star_eq_neg hp hr)
  rw [dot_add_right, dot_smul_right, dot_one_right] at h
  linarith

/-! ### The four systems of linear equations -/

/-- The pairs `(u, d)` with `u p = r d` and `d p = -(r u)`. -/
noncomputable def leftSystem (p r : Tower ℝ k) : Submodule ℝ (Tower ℝ k × Tower ℝ k) where
  carrier := {x | x.1 * p = r * x.2 ∧ x.2 * p = -(r * x.1)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, Prod.snd_add, add_mul, mul_add, h1, h3]
    · rw [Prod.fst_add, Prod.snd_add, add_mul, mul_add, h2, h4, neg_add]
  smul_mem' := by
    rintro t x ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc', mul_smul_comm', h1]
    · rw [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc', mul_smul_comm', h2, smul_neg]

/-- The pairs `(c, d)` with `c p = d r` and `d p = -(c r)`. -/
noncomputable def rightSystem (p r : Tower ℝ k) : Submodule ℝ (Tower ℝ k × Tower ℝ k) where
  carrier := {x | x.1 * p = x.2 * r ∧ x.2 * p = -(x.1 * r)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, Prod.snd_add, add_mul, add_mul, h1, h3]
    · rw [Prod.fst_add, Prod.snd_add, add_mul, add_mul, h2, h4, neg_add]
  smul_mem' := by
    rintro t x ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc', smul_mul_assoc', h1]
    · rw [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc', smul_mul_assoc', h2, smul_neg]

/-- The pairs `(c, d)` with `p c = star s d` and `d p = s c`. -/
noncomputable def mixedSystem (p s : Tower ℝ k) : Submodule ℝ (Tower ℝ k × Tower ℝ k) where
  carrier := {x | p * x.1 = star s * x.2 ∧ x.2 * p = s * x.1}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, Prod.snd_add, mul_add, mul_add, h1, h3]
    · rw [Prod.fst_add, Prod.snd_add, add_mul, mul_add, h2, h4]
  smul_mem' := by
    rintro t x ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.smul_fst, Prod.smul_snd, mul_smul_comm', mul_smul_comm', h1]
    · rw [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc', mul_smul_comm', h2]

/-- The pairs `(c, d)` with `p c = star s d` and `p d = -(s c)`. -/
noncomputable def alignedSystem (p s : Tower ℝ k) : Submodule ℝ (Tower ℝ k × Tower ℝ k) where
  carrier := {x | p * x.1 = star s * x.2 ∧ p * x.2 = -(s * x.1)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, Prod.snd_add, mul_add, mul_add, h1, h3]
    · rw [Prod.fst_add, Prod.snd_add, mul_add, mul_add, h2, h4, neg_add]
  smul_mem' := by
    rintro t x ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.smul_fst, Prod.smul_snd, mul_smul_comm', mul_smul_comm', h1]
    · rw [Prod.smul_fst, Prod.smul_snd, mul_smul_comm', mul_smul_comm', h2, smul_neg]

/-! ### The kernels in terms of the systems -/

/-- For pure `p` and `r`, `(p, r) (c, d) = 0` exactly when `(star c, d)` solves the left system. -/
theorem mk_mul_mk_eq_zero_iff_leftSystem {p r : Tower ℝ k} (hp : star p = -p) (hr : star r = -r)
    (c d : Tower ℝ k) : mk p r * mk c d = 0 ↔ (star c, d) ∈ leftSystem p r := by
  change _ ↔ star c * p = r * d ∧ d * p = -(r * star c)
  rw [mk_mul_mk, zero_eq_mk, mk_inj, sub_eq_zero, add_eq_zero_iff_eq_neg,
    ← star_inj (x := p * c), star_mul, star_mul, star_star, hp, hr, mul_neg, neg_mul, neg_inj]

theorem finrank_leftSystem {p r : Tower ℝ k} (hp : star p = -p) (hr : star r = -r) :
    finrank ℝ (leftSystem p r) = finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk p r))) := by
  let e : LinearMap.ker (mulLeft ℝ (k + 1) (mk p r)) ≃ₗ[ℝ] leftSystem p r :=
    { toFun := fun x => ⟨(star (CayleyDickson.re (A := Tower ℝ k) x.1),
          CayleyDickson.im (A := Tower ℝ k) x.1),
        (mk_mul_mk_eq_zero_iff_leftSystem hp hr _ _).1 x.2⟩
      invFun := fun y => ⟨mk (star y.1.1) y.1.2, by
        have h := (mk_mul_mk_eq_zero_iff_leftSystem hp hr (star y.1.1) y.1.2).2
          (by rw [star_star]; exact y.2)
        exact h⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (star_add _ _) rfl)
      map_smul' := fun t x => Subtype.ext (Prod.ext (star_smul' t _) rfl)
      left_inv := fun x => Subtype.ext (by
        change mk (star (star (CayleyDickson.re (A := Tower ℝ k) x.1)))
          (CayleyDickson.im (A := Tower ℝ k) x.1) = x.1
        rw [star_star]
        rfl)
      right_inv := fun y => Subtype.ext (Prod.ext (star_star _) rfl) }
  exact e.finrank_eq.symm

/-- `((p, 0), (r, 0)) ((a, b), (c, d)) = 0` splits into the left system for `(star a, c)` and the
right system for `(b, d)`. -/
theorem low_low_mul_eq_zero_iff {p r : Tower ℝ k} (hp : star p = -p) (hr : star r = -r)
    (a b c d : Tower ℝ k) :
    mk (mk p 0) (mk r 0) * mk (mk a b) (mk c d) = 0 ↔
      (star a, c) ∈ leftSystem p r ∧ (b, d) ∈ rightSystem p r := by
  rw [← mk_mul_mk_eq_zero_iff_leftSystem hp hr]
  change _ ↔ _ ∧ (b * p = d * r ∧ d * p = -(b * r))
  have key : mk (mk p 0) (mk r 0) * mk (mk a b) (mk c d) =
      mk (mk (p * a - star c * r) (b * p - d * r))
        (mk (c * p + r * star a) (-(d * p) - b * r)) := by
    simp only [mk_mul_mk, star_mk, hp, hr]
    simp only [mul_zero, zero_mul, star_zero, sub_zero, add_zero, zero_add, mul_neg, neg_mul,
      neg_neg]
    refine mk_inj.2 ⟨?_, ?_⟩
    · rw [sub_eq_add_neg, neg_mk, add_mk]
      refine mk_inj.2 ⟨by abel, by abel⟩
    · rw [add_mk]
      refine mk_inj.2 ⟨by abel, by abel⟩
  rw [key, mk_mul_mk, zero_eq_mk (k + 1), mk_inj, zero_eq_mk k, mk_inj, mk_inj, mk_inj,
    sub_eq_zero (a := b * p), neg_sub_left, neg_eq_zero, add_eq_zero_iff_eq_neg' (b := d * p)]
  tauto

/-- `((p, 0), (0, s)) ((a, b), (c, d)) = 0` splits into the mixed system for `(a, d)` and for
`(star c, b)`. -/
theorem low_high_mul_eq_zero_iff {p s : Tower ℝ k} (hp : star p = -p) (a b c d : Tower ℝ k) :
    mk (mk p 0) (mk 0 s) * mk (mk a b) (mk c d) = 0 ↔
      (a, d) ∈ mixedSystem p s ∧ (star c, b) ∈ mixedSystem p s := by
  change _ ↔ (p * a = star s * d ∧ d * p = s * a) ∧ (p * star c = star s * b ∧ b * p = s * star c)
  have key : mk (mk p 0) (mk 0 s) * mk (mk a b) (mk c d) =
      mk (mk (p * a - star s * d) (b * p - s * star c))
        (mk (c * p + star b * s) (-(d * p) + s * a)) := by
    simp only [mk_mul_mk, star_mk, hp]
    simp only [mul_zero, zero_mul, star_zero, sub_zero, zero_sub, add_zero, zero_add, mul_neg,
      neg_mul, neg_neg, star_neg, star_star]
    refine mk_inj.2 ⟨?_, ?_⟩
    · rw [sub_eq_add_neg, neg_mk, add_mk]
      refine mk_inj.2 ⟨by abel, by abel⟩
    · rw [add_mk]
  have h3 : c * p = -(star b * s) ↔ p * star c = star s * b := by
    rw [← star_inj, star_neg, star_mul, star_mul, star_star, hp, neg_mul, neg_inj]
  rw [key, zero_eq_mk (k + 1), mk_inj, zero_eq_mk k, mk_inj, mk_inj, sub_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg, h3, neg_add_eq_zero]
  tauto

/-- If a linear equivalence `φ` onto pairs carries `z x = 0` to membership in `S` and `T`, the
nullity of `z` is `dim S + dim T`. -/
theorem finrank_ker_eq_add {z : Tower ℝ (k + 2)} (S T : Submodule ℝ (Tower ℝ k × Tower ℝ k))
    (φ : Tower ℝ (k + 2) ≃ₗ[ℝ] (Tower ℝ k × Tower ℝ k) × (Tower ℝ k × Tower ℝ k))
    (h : ∀ x, z * x = 0 ↔ (φ x).1 ∈ S ∧ (φ x).2 ∈ T) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) z)) = finrank ℝ S + finrank ℝ T := by
  let e : LinearMap.ker (mulLeft ℝ (k + 2) z) ≃ₗ[ℝ] S × T :=
    { toFun := fun x => (⟨(φ x.1).1, ((h x.1).1 x.2).1⟩, ⟨(φ x.1).2, ((h x.1).1 x.2).2⟩)
      invFun := fun y => ⟨φ.symm (y.1.1, y.2.1), (h _).2 (by
        rw [LinearEquiv.apply_symm_apply]
        exact ⟨y.1.2, y.2.2⟩)⟩
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact congrArg Prod.fst (map_add φ x.1 y.1)
        · exact congrArg Prod.snd (map_add φ x.1 y.1)
      map_smul' := fun t x => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact congrArg Prod.fst (map_smul φ t x.1)
        · exact congrArg Prod.snd (map_smul φ t x.1)
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => by
        have hy := φ.apply_symm_apply (y.1.1, y.2.1)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hy)) (Subtype.ext (congrArg Prod.snd hy)) }
  rw [e.finrank_eq, finrank_prod]

/-- `((a, b), (c, d)) ↦ ((star a, c), (b, d))`. -/
noncomputable def quartersLow (k : ℕ) :
    Tower ℝ (k + 2) ≃ₗ[ℝ] (Tower ℝ k × Tower ℝ k) × (Tower ℝ k × Tower ℝ k) where
  toFun x :=
    ((star (CayleyDickson.re (A := Tower ℝ k) (CayleyDickson.re (A := Tower ℝ (k + 1)) x)),
      CayleyDickson.re (A := Tower ℝ k) (CayleyDickson.im (A := Tower ℝ (k + 1)) x)),
     (CayleyDickson.im (A := Tower ℝ k) (CayleyDickson.re (A := Tower ℝ (k + 1)) x),
      CayleyDickson.im (A := Tower ℝ k) (CayleyDickson.im (A := Tower ℝ (k + 1)) x)))
  map_add' _ _ := Prod.ext (Prod.ext (star_add _ _) rfl) rfl
  map_smul' t _ := Prod.ext (Prod.ext (star_smul' t _) rfl) rfl
  invFun y := mk (mk (star y.1.1) y.2.1) (mk y.1.2 y.2.2)
  left_inv x := by
    change mk (mk (star (star (CayleyDickson.re (A := Tower ℝ k)
      (CayleyDickson.re (A := Tower ℝ (k + 1)) x)))) _) _ = x
    rw [star_star]
    rfl
  right_inv _ := Prod.ext (Prod.ext (star_star _) rfl) rfl

/-- `((a, b), (c, d)) ↦ ((a, d), (star c, b))`. -/
noncomputable def quartersHigh (k : ℕ) :
    Tower ℝ (k + 2) ≃ₗ[ℝ] (Tower ℝ k × Tower ℝ k) × (Tower ℝ k × Tower ℝ k) where
  toFun x :=
    ((CayleyDickson.re (A := Tower ℝ k) (CayleyDickson.re (A := Tower ℝ (k + 1)) x),
      CayleyDickson.im (A := Tower ℝ k) (CayleyDickson.im (A := Tower ℝ (k + 1)) x)),
     (star (CayleyDickson.re (A := Tower ℝ k) (CayleyDickson.im (A := Tower ℝ (k + 1)) x)),
      CayleyDickson.im (A := Tower ℝ k) (CayleyDickson.re (A := Tower ℝ (k + 1)) x)))
  map_add' _ _ := Prod.ext rfl (Prod.ext (star_add _ _) rfl)
  map_smul' t _ := Prod.ext rfl (Prod.ext (star_smul' t _) rfl)
  invFun y := mk (mk y.1.1 y.2.2) (mk (star y.2.1) y.1.2)
  left_inv x := by
    change mk _ (mk (star (star (CayleyDickson.re (A := Tower ℝ k)
      (CayleyDickson.im (A := Tower ℝ (k + 1)) x)))) _) = x
    rw [star_star]
    rfl
  right_inv _ := Prod.ext rfl (Prod.ext (star_star _) rfl)

/-- For pure `p` and `r`, `N((p, 0), (r, 0))` is `N(p, r)` plus the dimension of the right
system. -/
theorem finrank_ker_low_low_eq_add {p r : Tower ℝ k} (hp : star p = -p) (hr : star r = -r) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p 0) (mk r 0)))) =
      finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk p r))) + finrank ℝ (rightSystem p r) := by
  rw [← finrank_leftSystem hp hr]
  refine finrank_ker_eq_add _ _ (quartersLow k) fun x => ?_
  exact low_low_mul_eq_zero_iff hp hr _ _ _ _

/-- For pure `p` and every `s`, `N((p, 0), (0, s))` is twice the dimension of the mixed system. -/
theorem finrank_ker_low_high_eq_two_mul {p s : Tower ℝ k} (hp : star p = -p) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p 0) (mk 0 s)))) =
      2 * finrank ℝ (mixedSystem p s) := by
  rw [two_mul]
  refine finrank_ker_eq_add _ _ (quartersHigh k) fun x => ?_
  exact low_high_mul_eq_zero_iff hp _ _ _ _

/-! ### Real parts that vanish -/

/-- `|a| ^ 2 > 0` for `a ≠ 0`. -/
private theorem dot_self_pos {a : Tower ℝ k} (ha : a ≠ 0) : 0 < dot k a a := by
  have hsq : ∀ t : ℝ, 0 ≤ t * t := fun t => mul_self_nonneg t
  rcases (dot_self_nonneg hsq k a).lt_or_eq with h | h
  · exact h
  · exact absurd (eq_zero_of_dot_self_eq_zero hsq h.symm) ha

private theorem re_eq_zero_of_mem_leftSystem {p r u d : Tower ℝ k} (hp : star p = -p)
    (hr : star r = -r) (hpr : 0 < dot k p p + dot k r r) (h : (u, d) ∈ leftSystem p r) :
    re k u = 0 ∧ re k d = 0 := by
  obtain ⟨h1, h2⟩ : u * p = r * d ∧ d * p = -(r * u) := h
  have a1 := dot_mul_right_of_star_eq_neg hp u r
  have a2 := dot_mul_left_of_star_eq_neg hr u p
  have a3 := dot_mul_right_of_star_eq_neg hp d r
  have a4 := dot_mul_left_of_star_eq_neg hr d p
  have b1 := dot_mul_self_left k r d
  have b2 := dot_mul_self_left k r u
  have b3 := dot_mul_self_right k u p
  have b4 := dot_mul_self_right k d p
  rw [h1] at a1 b3
  rw [h2, dot_neg_left] at a3 b4
  constructor
  · have : (dot k p p + dot k r r) * re k u = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hpr.ne'
  · have : (dot k p p + dot k r r) * re k d = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hpr.ne'

private theorem re_eq_zero_of_mem_rightSystem {p r c d : Tower ℝ k} (hp : star p = -p)
    (hr : star r = -r) (hpr : dot k p p ≠ dot k r r ∨ dot k p r ≠ 0)
    (h : (c, d) ∈ rightSystem p r) : re k c = 0 ∧ re k d = 0 := by
  obtain ⟨h1, h2⟩ : c * p = d * r ∧ d * p = -(c * r) := h
  have a1 := dot_mul_right_of_star_eq_neg hp c r
  have a2 := dot_mul_right_of_star_eq_neg hr c p
  have a3 := dot_mul_right_of_star_eq_neg hp d r
  have a4 := dot_mul_right_of_star_eq_neg hr d p
  have b1 := dot_mul_self_right k d r
  have b2 := dot_mul_self_right k c r
  have b3 := dot_mul_self_right k c p
  have b4 := dot_mul_self_right k d p
  rw [dot_mul_swap hp hr] at a1 a3
  rw [h1] at a1 b3
  rw [h2, dot_neg_left] at a3 b4
  set P := dot k p p
  set ρ := dot k r r
  set b := dot k p r
  have e1 : (ρ - P) * re k d = 2 * b * re k c := by linarith
  have e2 : (ρ - P) * re k c = -(2 * b * re k d) := by linarith
  have hpos : 0 < (ρ - P) ^ 2 + (2 * b) ^ 2 := by
    rcases hpr with h | h
    · have : 0 < (ρ - P) ^ 2 := by
        have := sub_ne_zero.2 (Ne.symm h)
        positivity
      positivity
    · positivity
  constructor
  · have : ((ρ - P) ^ 2 + (2 * b) ^ 2) * re k c = 0 := by
      linear_combination (ρ - P) * e2 - 2 * b * e1
    exact (mul_eq_zero.1 this).resolve_left hpos.ne'
  · have : ((ρ - P) ^ 2 + (2 * b) ^ 2) * re k d = 0 := by
      linear_combination (ρ - P) * e1 + 2 * b * e2
    exact (mul_eq_zero.1 this).resolve_left hpos.ne'

private theorem re_eq_zero_of_mem_mixedSystem {p r c d : Tower ℝ k} (hp : star p = -p)
    (hr : star r = -r) (hpr : dot k p p ≠ dot k r r) (h : (c, d) ∈ mixedSystem p r) :
    re k d = 0 := by
  obtain ⟨h1, h2⟩ : p * c = star r * d ∧ d * p = r * c := h
  rw [hr, neg_mul] at h1
  have a1 := dot_mul_left_of_star_eq_neg hp c r
  have a2 := dot_mul_left_of_star_eq_neg hr c p
  have a3 := dot_mul_right_of_star_eq_neg hp d r
  have a4 := dot_mul_left_of_star_eq_neg hr d p
  have b1 := dot_mul_self_left k p c
  have b2 := dot_mul_self_left k r d
  have b3 := dot_mul_self_left k r c
  have b4 := dot_mul_self_right k d p
  rw [dot_mul_swap hp hr] at a2
  rw [h1, dot_neg_left] at a1 b1
  rw [h2] at a3 b4
  have hP : 0 ≤ dot k p p := dot_self_nonneg (fun t : ℝ => mul_self_nonneg t) k p
  have hρ : 0 ≤ dot k r r := dot_self_nonneg (fun t : ℝ => mul_self_nonneg t) k r
  have hs : 0 < dot k p p + dot k r r := by
    rcases hP.lt_or_eq with h | h
    · linarith
    · rcases hρ.lt_or_eq with h' | h'
      · linarith
      · exact absurd (h.symm.trans h') hpr
  have hc : re k c = 0 := by
    have : (dot k p p + dot k r r) * re k c = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  rw [hc] at a2
  have : (dot k p p - dot k r r) * re k d = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hpr)

private theorem re_eq_zero_of_mem_alignedSystem {p r c d : Tower ℝ k} (hp : star p = -p)
    (hr : star r = -r) (hpr : dot k p p ≠ dot k r r) (h : (c, d) ∈ alignedSystem p r) :
    re k d = 0 := by
  obtain ⟨h1, h2⟩ : p * c = star r * d ∧ p * d = -(r * c) := h
  rw [hr, neg_mul] at h1
  have a1 := dot_mul_left_of_star_eq_neg hp c r
  have a2 := dot_mul_left_of_star_eq_neg hr c p
  have a3 := dot_mul_left_of_star_eq_neg hp d r
  have a4 := dot_mul_left_of_star_eq_neg hr d p
  have b1 := dot_mul_self_left k p c
  have b2 := dot_mul_self_left k r d
  have b3 := dot_mul_self_left k r c
  have b4 := dot_mul_self_left k p d
  rw [dot_mul_swap hp hr] at a2 a4
  rw [h1, dot_neg_left] at a1 b1
  rw [h2, dot_neg_left] at a3 b4
  set P := dot k p p
  set ρ := dot k r r
  set b := dot k p r
  have e1 : (P + ρ) * re k c = -(2 * b * re k d) := by linarith
  have e2 : (P + ρ) * re k d = -(2 * b * re k c) := by linarith
  have hsq : ∀ t : ℝ, 0 ≤ t * t := fun t => mul_self_nonneg t
  have hplus : 0 < P + ρ + 2 * b := by
    have h3 := dot_self_nonneg hsq k (p + r)
    have h4 := dot_add_self p r
    rcases h3.lt_or_eq with h5 | h5
    · linarith
    · have h6 := eq_zero_of_dot_self_eq_zero hsq h5.symm
      exact absurd (by rw [eq_neg_of_add_eq_zero_left h6, dot_neg_left, dot_neg_right, neg_neg] :
        dot k p p = dot k r r) hpr
  have hminus : 0 < P + ρ - 2 * b := by
    have h3 := dot_self_nonneg hsq k (p - r)
    have h4 := dot_sub_self p r
    rcases h3.lt_or_eq with h5 | h5
    · linarith
    · have h6 := eq_zero_of_dot_self_eq_zero hsq h5.symm
      exact absurd (by rw [sub_eq_zero.1 h6] : dot k p p = dot k r r) hpr
  have h5 : (P + ρ + 2 * b) * (re k c + re k d) = 0 := by linear_combination e1 + e2
  have h6 : (P + ρ - 2 * b) * (re k c - re k d) = 0 := by linear_combination e1 - e2
  have h7 := (mul_eq_zero.1 h5).resolve_left hplus.ne'
  have h8 := (mul_eq_zero.1 h6).resolve_left hminus.ne'
  linarith

/-! ### The aligned system -/

/-- For pure `r` the aligned system is the sum of the kernels of `p + r` and `p - r`, in the
coordinates `c + d` and `c - d`. -/
theorem finrank_alignedSystem_pure {p r : Tower ℝ k} (hr : star r = -r) :
    finrank ℝ (alignedSystem p r) = finrank ℝ (LinearMap.ker (mulLeft ℝ k (p + r))) +
      finrank ℝ (LinearMap.ker (mulLeft ℝ k (p - r))) := by
  have key : ∀ c d : Tower ℝ k, (c, d) ∈ alignedSystem p r ↔
      (p + r) * (c + d) = 0 ∧ (p - r) * (c - d) = 0 := by
    intro c d
    change p * c = star r * d ∧ p * d = -(r * c) ↔ _
    have e1 : (p + r) * (c + d) = (p * c + r * d) + (p * d + r * c) := by
      rw [add_mul, mul_add, mul_add]
      abel
    have e2 : (p - r) * (c - d) = (p * c + r * d) - (p * d + r * c) := by
      rw [sub_mul, mul_sub, mul_sub]
      abel
    rw [hr, neg_mul, ← add_eq_zero_iff_eq_neg, ← add_eq_zero_iff_eq_neg, e1, e2]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp
    · rintro ⟨h1, h2⟩
      have h3 := eq_neg_of_add_eq_zero_left h1
      have h4 := sub_eq_zero.1 h2
      have h5 : p * d + r * c = 0 := by
        have h6 : (p * d + r * c) + (p * d + r * c) = 0 := by
          nth_rewrite 1 [← h4]
          rw [h3, neg_add_cancel]
        have h7 : (2 : ℝ) • (p * d + r * c) = 0 := by rw [two_smul, h6]
        exact (smul_eq_zero.1 h7).resolve_left two_ne_zero
      exact ⟨by rw [h4, h5], h5⟩
  have half : ∀ x : Tower ℝ k, (2⁻¹ : ℝ) • (x + x) = x := fun x => by
    rw [← two_smul ℝ x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  let e : alignedSystem p r ≃ₗ[ℝ] LinearMap.ker (mulLeft ℝ k (p + r)) ×
      LinearMap.ker (mulLeft ℝ k (p - r)) :=
    { toFun := fun x => (⟨x.1.1 + x.1.2, ((key _ _).1 x.2).1⟩, ⟨x.1.1 - x.1.2, ((key _ _).1 x.2).2⟩)
      invFun := fun y => ⟨((2⁻¹ : ℝ) • (y.1.1 + y.2.1), (2⁻¹ : ℝ) • (y.1.1 - y.2.1)),
        (key _ _).2 (by
        have h1 : (p + r) * y.1.1 = 0 := y.1.2
        have h2 : (p - r) * y.2.1 = 0 := y.2.2
        rw [← smul_add, ← smul_sub, mul_smul_comm', mul_smul_comm',
          show y.1.1 + y.2.1 + (y.1.1 - y.2.1) = y.1.1 + y.1.1 by abel,
          show y.1.1 + y.2.1 - (y.1.1 - y.2.1) = y.2.1 + y.2.1 by abel, mul_add, mul_add, h1, h2]
        simp)⟩
      map_add' := fun x y => Prod.ext (Subtype.ext (add_add_add_comm _ _ _ _))
        (Subtype.ext (add_sub_add_comm _ _ _ _))
      map_smul' := fun t x => Prod.ext (Subtype.ext (smul_add t _ _).symm)
        (Subtype.ext (smul_sub t _ _).symm)
      left_inv := fun x => Subtype.ext (Prod.ext
        (by
          change (2⁻¹ : ℝ) • (x.1.1 + x.1.2 + (x.1.1 - x.1.2)) = x.1.1
          rw [show x.1.1 + x.1.2 + (x.1.1 - x.1.2) = x.1.1 + x.1.1 by abel, half])
        (by
          change (2⁻¹ : ℝ) • (x.1.1 + x.1.2 - (x.1.1 - x.1.2)) = x.1.2
          rw [show x.1.1 + x.1.2 - (x.1.1 - x.1.2) = x.1.2 + x.1.2 by abel, half]))
      right_inv := fun y => Prod.ext
        (Subtype.ext (by
          change (2⁻¹ : ℝ) • (y.1.1 + y.2.1) + (2⁻¹ : ℝ) • (y.1.1 - y.2.1) = y.1.1
          rw [← smul_add, show y.1.1 + y.2.1 + (y.1.1 - y.2.1) = y.1.1 + y.1.1 by abel, half]))
        (Subtype.ext (by
          change (2⁻¹ : ℝ) • (y.1.1 + y.2.1) - (2⁻¹ : ℝ) • (y.1.1 - y.2.1) = y.2.1
          rw [← smul_sub, show y.1.1 + y.2.1 - (y.1.1 - y.2.1) = y.2.1 + y.2.1 by abel, half])) }
  rw [e.finrank_eq, finrank_prod]

/-- For real `t ≠ 0` the aligned system is a copy of the eigenspace of `x ↦ star p (p x)` at
`t ^ 2`. -/
theorem finrank_alignedSystem_real {p : Tower ℝ k} (hp : star p = -p) {t : ℝ} (ht : t ≠ 0) :
    finrank ℝ (alignedSystem p (t • 1)) = finrank ℝ (End.eigenspace (gramEnd p) (t ^ 2)) := by
  have hst : star (t • (1 : Tower ℝ k)) = t • 1 := by rw [star_smul', star_one]
  have key : ∀ c d : Tower ℝ k, (c, d) ∈ alignedSystem p (t • 1) ↔
      c ∈ End.eigenspace (gramEnd p) (t ^ 2) ∧ d = t⁻¹ • (p * c) := by
    intro c d
    change p * c = star (t • (1 : Tower ℝ k)) * d ∧ p * d = -(t • (1 : Tower ℝ k) * c) ↔ _
    rw [hst, smul_mul_assoc', smul_mul_assoc', one_mul, one_mul, End.mem_eigenspace_iff,
      gramEnd_apply, hp, neg_mul]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by rw [h1, smul_smul, inv_mul_cancel₀ ht, one_smul]⟩
      rw [h1, mul_smul_comm', h2, smul_neg, neg_neg, smul_smul, pow_two]
    · rintro ⟨h1, rfl⟩
      refine ⟨by rw [smul_smul, mul_inv_cancel₀ ht, one_smul], ?_⟩
      rw [mul_smul_comm', ← neg_neg (p * (p * c)), h1, smul_neg, smul_smul, pow_two, ← mul_assoc,
        inv_mul_cancel₀ ht, one_mul]
  let e : alignedSystem p (t • 1) ≃ₗ[ℝ] End.eigenspace (gramEnd p) (t ^ 2) :=
    { toFun := fun x => ⟨x.1.1, ((key _ _).1 x.2).1⟩
      invFun := fun y => ⟨(y.1, t⁻¹ • (p * y.1)), (key _ _).2 ⟨y.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (Prod.ext rfl ((key _ _).1 x.2).2.symm)
      right_inv := fun _ => rfl }
  exact e.finrank_eq

/-! ### The three values -/

/-- `N((p, 0), (r, 0)) = 2 N(p, r)` for pure `p` and `r` with `|p| ≠ |r|` or `⟨p, r⟩ ≠ 0`; either
condition excludes `p = r = 0`. -/
theorem finrank_ker_mulLeft_low_low {p r : Tower ℝ k} (hp : star p = -p) (hr : star r = -r)
    (hpr : dot k p p ≠ dot k r r ∨ dot k p r ≠ 0) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p 0) (mk r 0)))) =
      2 * finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk p r))) := by
  have hne : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    simp [dot_zero_left] at hpr
  have hsq : ∀ t : ℝ, 0 ≤ t * t := fun t => mul_self_nonneg t
  have hpos : 0 < dot k p p + dot k r r := by
    have h1 := dot_self_nonneg hsq k p
    have h2 := dot_self_nonneg hsq k r
    rcases hne with h | h
    · linarith [dot_self_pos h]
    · linarith [dot_self_pos h]
  have hz : mk p r ≠ 0 := by
    rw [zero_eq_mk, Ne, mk_inj]
    tauto
  have hy : mk (mk p 0) (mk r 0) ≠ 0 := by
    rw [zero_eq_mk, zero_eq_mk, Ne, mk_inj, mk_inj, mk_inj]
    tauto
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · have n1 := finrank_ker_mulLeft_eq_zero_of_le_three (by omega : k + 2 ≤ 3) hy
    have n2 := finrank_ker_mulLeft_eq_zero_of_le_three (by omega : k + 1 ≤ 3) hz
    omega
  have d1 := four_dvd_finrank_ker_mulLeft_of_ne_zero hk hz
  have d2 : 4 ∣ finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p 0) (mk r 0)))) :=
    four_dvd_finrank_ker_mulLeft_of_ne_zero (by omega : 1 ≤ k + 1) hy
  have hadd := finrank_ker_low_low_eq_add hp hr
  let φ : (Tower ℝ k × Tower ℝ k) →ₗ[ℝ] (Tower ℝ k × Tower ℝ k) :=
    LinearMap.prodMap LinearMap.id (-LinearMap.id)
  have hφ : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 : a = c := congrArg Prod.fst h
    have h2 : -b = -d := congrArg Prod.snd h
    rw [h1, neg_injective h2]
  let g : Tower ℝ k →ₗ[ℝ] ℝ :=
    { toFun := fun x => dot k x r
      map_add' := fun _ _ => dot_add_left k _ _ _
      map_smul' := fun _ _ => dot_smul_left k _ _ _ }
  let f : (Tower ℝ k × Tower ℝ k) →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap g g
  have hf : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have l1 := finrank_le_finrank_add_of_ker (leftSystem p r) (rightSystem p r) φ hφ f (by
    rintro ⟨u, d⟩ hx h0
    obtain ⟨hu, hd⟩ := re_eq_zero_of_mem_leftSystem hp hr hpos hx
    have e1 := mul_eq_neg_mul_of_orthogonal hr hu (congrArg Prod.fst h0)
    have e2 := mul_eq_neg_mul_of_orthogonal hr hd (congrArg Prod.snd h0)
    obtain ⟨h1, h2⟩ : u * p = r * d ∧ d * p = -(r * u) := hx
    change u * p = -d * r ∧ -d * p = -(u * r)
    exact ⟨by rw [h1, e2, neg_mul], by rw [neg_mul, h2, e1, neg_neg]⟩)
  have l2 := finrank_le_finrank_add_of_ker (rightSystem p r) (leftSystem p r) φ hφ f (by
    rintro ⟨u, d⟩ hx h0
    obtain ⟨hu, hd⟩ := re_eq_zero_of_mem_rightSystem hp hr hpr hx
    have e1 := mul_eq_neg_mul_of_orthogonal hr hu (congrArg Prod.fst h0)
    have e2 := mul_eq_neg_mul_of_orthogonal hr hd (congrArg Prod.snd h0)
    obtain ⟨h1, h2⟩ : u * p = d * r ∧ d * p = -(u * r) := hx
    change u * p = r * -d ∧ -d * p = -(r * u)
    exact ⟨by rw [h1, mul_neg, e2, neg_neg], by rw [neg_mul, h2, e1]⟩)
  rw [hf, finrank_leftSystem hp hr] at l1 l2
  omega

/-- `N((p, 0), (0, r)) = 2 (N(p + r) + N(p - r))` for pure `p` and `r` with `|p| ≠ |r|`. -/
theorem finrank_ker_mulLeft_low_high {p r : Tower ℝ k} (hp : star p = -p)
    (hr : star r = -r) (hpr : dot k p p ≠ dot k r r) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p 0) (mk 0 r)))) =
      2 * (finrank ℝ (LinearMap.ker (mulLeft ℝ k (p + r))) +
        finrank ℝ (LinearMap.ker (mulLeft ℝ k (p - r)))) := by
  have hadd := finrank_ker_low_high_eq_two_mul (s := r) hp
  have hy : mk (mk p 0) (mk 0 r) ≠ 0 := by
    intro h
    have h' : mk (mk p 0) (mk 0 r) = mk (mk 0 0) (mk 0 0) := h
    rw [mk_inj, mk_inj, mk_inj] at h'
    obtain ⟨⟨rfl, -⟩, -, rfl⟩ := h'
    exact hpr rfl
  have hplus : p + r ≠ 0 := fun h => hpr (by
    rw [eq_neg_of_add_eq_zero_left h, dot_neg_left, dot_neg_right, neg_neg])
  have hminus : p - r ≠ 0 := fun h => hpr (by rw [sub_eq_zero.1 h])
  rcases Nat.lt_or_ge 1 k with h2 | h2
  swap
  · have n1 := finrank_ker_mulLeft_eq_zero_of_le_three (by omega : k + 2 ≤ 3) hy
    have n2 := finrank_ker_mulLeft_eq_zero_of_le_three (by omega : k ≤ 3) hplus
    have n3 := finrank_ker_mulLeft_eq_zero_of_le_three (by omega : k ≤ 3) hminus
    omega
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hk : 1 ≤ n := by omega
  have d1 : 4 ∣ finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 1 + 2) (mk (mk p 0) (mk 0 r)))) :=
    four_dvd_finrank_ker_mulLeft_of_ne_zero (by omega : 1 ≤ n + 1 + 1) hy
  have d2 := four_dvd_finrank_ker_mulLeft_of_ne_zero hk hplus
  have d3 := four_dvd_finrank_ker_mulLeft_of_ne_zero hk hminus
  have hW := finrank_alignedSystem_pure (p := p) hr
  let f : (Tower ℝ (n + 1) × Tower ℝ (n + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun x => dot (n + 1) x.2 p
      map_add' := fun _ _ => dot_add_left (n + 1) _ _ _
      map_smul' := fun _ _ => dot_smul_left (n + 1) _ _ _ }
  have hid : Function.Injective (LinearMap.id :
      (Tower ℝ (n + 1) × Tower ℝ (n + 1)) →ₗ[ℝ] (Tower ℝ (n + 1) × Tower ℝ (n + 1))) :=
    fun _ _ h => h
  have l1 := finrank_le_finrank_add_of_ker (mixedSystem p r) (alignedSystem p r) LinearMap.id hid f
    (by
      rintro ⟨c, d⟩ hx h0
      have e1 := mul_eq_neg_mul_of_orthogonal hp (re_eq_zero_of_mem_mixedSystem hp hr hpr hx) h0
      refine ⟨hx.1, ?_⟩
      have h2 : d * p = r * c := hx.2
      change p * d = -(r * c)
      rw [e1, h2])
  have l2 := finrank_le_finrank_add_of_ker (alignedSystem p r) (mixedSystem p r) LinearMap.id hid f
    (by
      rintro ⟨c, d⟩ hx h0
      have e1 := mul_eq_neg_mul_of_orthogonal hp (re_eq_zero_of_mem_alignedSystem hp hr hpr hx) h0
      exact ⟨hx.1, by
        have h2 : p * d = -(r * c) := hx.2
        change d * p = r * c
        rw [← neg_inj, ← e1, h2]⟩)
  rw [finrank_self] at l1 l2
  omega

/-- `N((p, 0), (0, t)) = 2 dim {x | star p (p x) = t ^ 2 x}` for pure `p` and real `t ≠ 0` with
`|p| ^ 2 ≠ t ^ 2`. -/
theorem finrank_ker_mulLeft_low_unit {p : Tower ℝ k} (hp : star p = -p) {t : ℝ} (ht : t ≠ 0)
    (hpt : dot k p p ≠ t ^ 2) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p 0) (mk 0 (t • 1))))) =
      2 * finrank ℝ (End.eigenspace (gramEnd p) (t ^ 2)) := by
  suffices h : mixedSystem p (t • 1) = alignedSystem p (t • 1) by
    rw [finrank_ker_low_high_eq_two_mul hp, ← finrank_alignedSystem_real hp ht, h]
  have hst : star (t • (1 : Tower ℝ k)) = t • 1 := by rw [star_smul', star_one]
  have hre : ∀ x : Tower ℝ k, dot k (p * x) 1 = -dot k x p := fun x => by
    rw [dot_mul_left_of_star_eq_neg hp, mul_one]
  have hre' : ∀ x : Tower ℝ k, dot k (x * p) 1 = -dot k x p := fun x => by
    rw [dot_mul_right_of_star_eq_neg hp, one_mul]
  have hP : 0 ≤ dot k p p := dot_self_nonneg (fun t : ℝ => mul_self_nonneg t) k p
  have hpos : 0 < dot k p p + t ^ 2 := by positivity
  ext ⟨c, d⟩
  change p * c = star (t • (1 : Tower ℝ k)) * d ∧ d * p = t • (1 : Tower ℝ k) * c ↔
    p * c = star (t • (1 : Tower ℝ k)) * d ∧ p * d = -(t • (1 : Tower ℝ k) * c)
  rw [hst, smul_mul_assoc', smul_mul_assoc', one_mul, one_mul]
  refine and_congr_right fun h1 => ?_
  have b1 := dot_mul_self_left k p c
  have b2 := hre c
  rw [h1, dot_smul_left] at b1 b2
  rw [dot_one_right] at b2
  constructor
  · intro h2
    have b3 := dot_mul_self_right k d p
    have b4 := hre' d
    rw [h2, dot_smul_left] at b3 b4
    rw [dot_one_right] at b4
    have hd : re k d = 0 := by
      have : (dot k p p + t ^ 2) * re k d = 0 := by linear_combination -b3 + t * b2
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    have hc : re k c = 0 := by
      have : (dot k p p + t ^ 2) * re k c = 0 := by linear_combination -b1 + t * b4
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    have hdp : dot k d p = 0 := by rw [hc, mul_zero] at b4; linarith
    rw [mul_eq_neg_mul_of_orthogonal hp hd hdp, h2]
  · intro h2
    have b3 := dot_mul_self_left k p d
    have b4 := hre d
    rw [h2, dot_neg_left, dot_smul_left] at b3 b4
    rw [dot_one_right] at b4
    have hd : re k d = 0 := by
      have : (dot k p p - t ^ 2) * re k d = 0 := by linear_combination -b3 - t * b2
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hpt)
    have hc : re k c = 0 := by
      have : (dot k p p - t ^ 2) * re k c = 0 := by linear_combination -b1 + t * b4
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hpt)
    have hdp : dot k d p = 0 := by rw [hc, mul_zero, neg_zero] at b4; linarith
    rw [← neg_inj, ← mul_eq_neg_mul_of_orthogonal hp hd hdp, h2]

/-- For pure `p` of any level `k` with `|p| ≠ 1` and every basis unit `e_i` of level `k + 1`, the
nullity of left multiplication by `((p, 0), e_i)` at level `k + 2` is divisible by `8`. For
`k ≤ 1` and for `e_i = 1` it is `0`. -/
theorem eight_dvd_finrank_ker_mulLeft_low_e {p : Tower ℝ k} (hp : star p = -p)
    (hp1 : dot k p p ≠ 1) (i : BitVec (k + 1)) :
    8 ∣ finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p 0) (e ℝ (k + 1) i)))) := by
  have hy : mk (mk p 0) (e ℝ (k + 1) i) ≠ 0 := by
    rw [zero_eq_mk, Ne, mk_inj]
    rintro ⟨-, h⟩
    have h1 : dot (k + 1) (e ℝ (k + 1) i) (e ℝ (k + 1) i) = 1 := by rw [dot_e_e, ite_eq_left rfl]
    rw [h, dot_zero_left] at h1
    exact zero_ne_one h1
  rcases Nat.lt_or_ge 1 k with h2 | h2
  swap
  · rw [finrank_ker_mulLeft_eq_zero_of_le_three (by omega : k + 2 ≤ 3) hy]
    exact dvd_zero 8
  by_cases hi : i = 0#(k + 1)
  · subst hi
    have hker : LinearMap.ker (mulLeft ℝ (k + 2) (mk (mk p 0) (e ℝ (k + 1) 0#(k + 1)))) = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun y hy' => ?_
      by_contra h0
      have h1 : mk (mk p 0) (e ℝ (k + 1) 0#(k + 1)) *
          mk (CayleyDickson.re (A := Tower ℝ (k + 1)) y)
            (CayleyDickson.im (A := Tower ℝ (k + 1)) y) = 0 := hy'
      have h3 : re (k + 1) (e ℝ (k + 1) 0#(k + 1)) = 0 :=
        (re_halves_eq_zero_of_mk_mul_eq_zero (fun t : ℝ => mul_self_nonneg t) h1 hy h0).2.1
      have h4 : dot (k + 1) (e ℝ (k + 1) 0#(k + 1)) (e ℝ (k + 1) 0#(k + 1)) = 1 := by
        rw [dot_e_e, ite_eq_left rfl]
      have h5 := dot_one_right (k + 1) (e ℝ (k + 1) 0#(k + 1))
      rw [← e_zero, h4, h3] at h5
      exact one_ne_zero h5
    rw [hker, finrank_bot]
    exact dvd_zero 8
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hk : 1 ≤ n := by omega
  rcases hm : i.msb with _ | _
  · rw [e_succ_of_not_msb hm]
    set j := i.setWidth (n + 1)
    have hj : j ≠ 0#(n + 1) := fun h => hi ((setWidth_eq_zero_iff hm).1 h)
    have hr : star (e ℝ (n + 1) j) = -e ℝ (n + 1) j := by rw [star_e, ite_eq_right hj]
    have hrr : dot (n + 1) (e ℝ (n + 1) j) (e ℝ (n + 1) j) = 1 := by rw [dot_e_e, ite_eq_left rfl]
    have hne : mk p (e ℝ (n + 1) j) ≠ 0 := by
      rw [zero_eq_mk, Ne, mk_inj]
      rintro ⟨-, h⟩
      rw [h, dot_zero_left] at hrr
      exact zero_ne_one hrr
    have h := finrank_ker_mulLeft_low_low hp hr (Or.inl (by rwa [hrr]))
    have d := four_dvd_finrank_ker_mulLeft_of_ne_zero (by omega : 1 ≤ n + 1) hne
    rw [h]
    omega
  · rw [e_succ_of_msb hm]
    set j := i.setWidth (n + 1)
    by_cases hj : j = 0#(n + 1)
    · rw [hj, e_zero]
      have h := finrank_ker_mulLeft_low_unit hp one_ne_zero (by rwa [one_pow])
      rw [one_smul, one_pow] at h
      have d := four_dvd_finrank_eigenspace_gramEnd hk p 1
      rw [h]
      omega
    · have hr : star (e ℝ (n + 1) j) = -e ℝ (n + 1) j := by rw [star_e, ite_eq_right hj]
      have hrr : dot (n + 1) (e ℝ (n + 1) j) (e ℝ (n + 1) j) = 1 := by rw [dot_e_e, ite_eq_left rfl]
      have hpr : dot (n + 1) p p ≠ dot (n + 1) (e ℝ (n + 1) j) (e ℝ (n + 1) j) := by rwa [hrr]
      have h := finrank_ker_mulLeft_low_high hp hr hpr
      have hplus : p + e ℝ (n + 1) j ≠ 0 := fun h => hpr (by
        rw [eq_neg_of_add_eq_zero_left h, dot_neg_left, dot_neg_right, neg_neg])
      have hminus : p - e ℝ (n + 1) j ≠ 0 := fun h => hpr (by rw [sub_eq_zero.1 h])
      have d2 := four_dvd_finrank_ker_mulLeft_of_ne_zero hk hplus
      have d3 := four_dvd_finrank_ker_mulLeft_of_ne_zero hk hminus
      rw [h]
      omega

end Tower

end CayleyDickson
