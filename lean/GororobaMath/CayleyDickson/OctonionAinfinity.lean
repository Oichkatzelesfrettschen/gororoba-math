/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlternativeIdentities
public import GororobaMath.CayleyDickson.Kaplansky
public import GororobaMath.CayleyDickson.NonAssociative
public import GororobaMath.CayleyDickson.PureDoublingTransport
public import GororobaMath.CayleyDickson.QuaternionRotations
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# No uncurved A-infinity structure on the octonions extends their product

Convention: `Tower ℝ 3` is the octonion algebra with the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, and `m_2` is that product. An uncurved structure has
`m_0 = 0`, so its relations of arity one, two and three read `m_1 m_1 = 0`,
`m_1 (a b) = (m_1 a) b + σ(a) (m_1 b)` and
`(a b) c - a (b c) = m_1 m_3 (a, b, c) + m_3 (m_1 a, b, c) + m_3 (σ a, m_1 b, c)
+ m_3 (σ a, σ b, m_1 c)`, where `σ` is the sign automorphism of the grading.
`Tower.UncurvedRelations` holds these three relations and no higher one, so each
nonexistence theorem covers every full A-infinity structure, and it places no degree or
parity condition on `m_3`.

The arity-three relation makes `m_1 = 0` impossible, since the octonions do not associate.
Each grading forces `m_1 = 0`:

* ungraded, a derivation is skew for the trace form, so `m_1 m_1 = 0` gives `m_1 = 0`, and
  with the opposite sign `σ = -1` the unit alone gives `m_1 = 0`;
* for a grading by `ℤ`, the powers of a nonzero element of nonzero degree are nonzero in
  infinitely many degrees, so the algebra sits in degree `0`;
* for a grading by `ℤ / 2`, given by an involutive automorphism `σ`, every odd superderivation
  is `0`. Its value on an odd element `u` commutes with `u` and is even, hence a scalar. Its value
  on an even element `a` times two independent odd elements of its kernel is a scalar, hence
  `0`. Then `a (m_1 u)` is a scalar for every even `a`, hence `m_1 u = 0`.

## Main results

* `Tower.UncurvedRelations.m1_ne_zero`: `m_1 ≠ 0` in every such structure on the octonions.
* `Tower.isEmpty_uncurvedRelations_id`, `Tower.isEmpty_uncurvedRelations_neg_id`: the
  ungraded case in both sign conventions.
* `Tower.false_of_uncurvedRelations_int`: the case of a grading by `ℤ`, for `m_1` of any nonzero
  degree.
* `Tower.false_of_uncurvedRelations_involution`: the case of a grading by `ℤ / 2`.
* `Tower.nonempty_uncurvedRelations_two`: the quaternions satisfy the relations with
  `m_1 = m_3 = 0`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

/-- The A-infinity relations of arity one, two and three without curvature, with the product of
`Tower ℝ k` as `m_2` and `σ` as the sign automorphism of the grading. -/
structure UncurvedRelations (k : ℕ) (σ : Tower ℝ k →ₗ[ℝ] Tower ℝ k) where
  /-- The differential. -/
  m1 : Tower ℝ k →ₗ[ℝ] Tower ℝ k
  /-- The ternary operation. -/
  m3 : Tower ℝ k →ₗ[ℝ] Tower ℝ k →ₗ[ℝ] Tower ℝ k →ₗ[ℝ] Tower ℝ k
  /-- The differential squares to zero. -/
  arity_one : ∀ a, m1 (m1 a) = 0
  /-- The differential satisfies the signed Leibniz rule. -/
  arity_two : ∀ a b, m1 (a * b) = m1 a * b + σ a * m1 b
  /-- The associator of the product is the boundary of the ternary operation. -/
  arity_three : ∀ a b c, a * b * c - a * (b * c) =
    m1 (m3 a b c) + m3 (m1 a) b c + m3 (σ a) (m1 b) c + m3 (σ a) (σ b) (m1 c)

/-- The differential of an uncurved structure on the octonions is not `0`. -/
theorem UncurvedRelations.m1_ne_zero {σ : Tower ℝ 3 →ₗ[ℝ] Tower ℝ 3}
    (S : UncurvedRelations 3 σ) : S.m1 ≠ 0 := by
  intro h
  apply octonion_e1_e2_e4_mul_assoc_ne (R := ℝ) two_ne_zero
  apply sub_eq_zero.1
  rw [S.arity_three]
  simp [h]

/-- The quaternions satisfy the three relations with `m_1 = m_3 = 0`. -/
theorem nonempty_uncurvedRelations_two : Nonempty (UncurvedRelations 2 LinearMap.id) :=
  ⟨{ m1 := 0
     m3 := 0
     arity_one := fun _ => rfl
     arity_two := fun a b => by
       rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, zero_mul,
         mul_zero, add_zero]
     arity_three := fun a b c => by
       rw [show a * b * c - a * (b * c) = 0 from associator_two a b c]
       simp only [LinearMap.zero_apply, add_zero] }⟩

private theorem eq_zero_of_eq_neg {x : Tower ℝ 3} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

private theorem eq_zero_of_mul_eq_zero_octonion {x y : Tower ℝ 3} (hx : x ≠ 0)
    (h : x * y = 0) : y = 0 := by
  have hxy := star_mul_mul_of_le_three (le_refl 3) x y
  rw [h, mul_zero] at hxy
  exact (smul_eq_zero.1 hxy.symm).resolve_left (dot_self_ne_zero mul_self_nonneg hx)

private theorem octonion_one_ne_zero : (1 : Tower ℝ 3) ≠ 0 := fun h => by
  have h' := congrArg (re 3) h
  rw [re_one, re_zero] at h'
  exact one_ne_zero h'

private theorem mul_self_of_re_eq_zero {q : Tower ℝ 3} (hq : re 3 q = 0) :
    q * q = -(dot 3 q q • (1 : Tower ℝ 3)) := by
  rw [mul_self_eq_smul_sub, hq, mul_zero, zero_smul, zero_sub]

/-- Ungraded, a square-zero derivation of the octonions is `0`. -/
theorem m1_eq_zero_of_id (S : UncurvedRelations 3 LinearMap.id) : S.m1 = 0 := by
  let D : derivationLie ℝ 3 := ⟨S.m1, fun x y => S.arity_two x y⟩
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply]
  apply eq_zero_of_dot_self_eq_zero (R := ℝ) mul_self_nonneg
  have h := derivation_skew D x (S.m1 x)
  change dot 3 (S.m1 x) (S.m1 x) + dot 3 x (S.m1 (S.m1 x)) = 0 at h
  rw [S.arity_one, dot_comm 3 x, dot_zero_left, add_zero] at h
  exact h

/-- With the opposite sign, `m_1 (a b) = (m_1 a) b - a (m_1 b)`, the unit forces `m_1 = 0`. -/
theorem m1_eq_zero_of_neg_id (S : UncurvedRelations 3 (-LinearMap.id)) : S.m1 = 0 := by
  have h1 : S.m1 1 = 0 := by
    have h := S.arity_two 1 1
    simp only [mul_one, LinearMap.neg_apply, LinearMap.id_apply, neg_mul, one_mul,
      add_neg_cancel] at h
    exact h
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.zero_apply]
  apply eq_zero_of_eq_neg
  have h := S.arity_two 1 b
  simp only [one_mul, h1, zero_mul, LinearMap.neg_apply, LinearMap.id_apply, neg_mul,
    zero_add] at h
  exact h

/-- No ungraded uncurved A-infinity structure on the octonions has their product as `m_2`. -/
theorem isEmpty_uncurvedRelations_id : IsEmpty (UncurvedRelations 3 LinearMap.id) :=
  ⟨fun S => S.m1_ne_zero (m1_eq_zero_of_id S)⟩

/-- The ungraded case with the opposite sign in the Leibniz rule. -/
theorem isEmpty_uncurvedRelations_neg_id : IsEmpty (UncurvedRelations 3 (-LinearMap.id)) :=
  ⟨fun S => S.m1_ne_zero (m1_eq_zero_of_neg_id S)⟩

/-- For a grading of the octonions by `ℤ`, a linear map of nonzero degree `d` is `0`. -/
theorem eq_zero_of_int_grading (V : ℤ → Submodule ℝ (Tower ℝ 3)) (hind : iSupIndep V)
    (htop : iSup V = ⊤) (hmul : ∀ i j, ∀ a ∈ V i, ∀ b ∈ V j, a * b ∈ V (i + j))
    (D : Tower ℝ 3 →ₗ[ℝ] Tower ℝ 3) (d : ℤ) (hd : d ≠ 0)
    (hD : ∀ i, ∀ a ∈ V i, D a ∈ V (i + d)) : D = 0 := by
  have hzero : ∀ i : ℤ, i ≠ 0 → ∀ x ∈ V i, x = 0 := by
    intro i hi x hx
    by_contra hx0
    let y : ℕ → Tower ℝ 3 := fun n => Nat.rec x (fun _ z => x * z) n
    have hy : ∀ n : ℕ, y n ∈ V (((n : ℤ) + 1) * i) := by
      intro n
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_add, one_mul]
        exact hx
      | succ n ih =>
        have h := hmul _ _ x hx _ ih
        have hdeg : (((n + 1 : ℕ) : ℤ) + 1) * i = i + ((n : ℤ) + 1) * i := by
          push_cast
          ring
        rw [hdeg]
        exact h
    have hy0 : ∀ n : ℕ, y n ≠ 0 := by
      intro n
      induction n with
      | zero => exact hx0
      | succ n ih => exact fun h => ih (eq_zero_of_mul_eq_zero_octonion hx0 h)
    have hinj : Function.Injective fun n : ℕ => ((n : ℤ) + 1) * i := by
      intro a b hab
      have h := mul_right_cancel₀ hi hab
      omega
    have hli : LinearIndependent ℝ y :=
      (hind.comp hinj).linearIndependent _ hy hy0
    have hcard := (hli.comp (Fin.val : Fin 9 → ℕ) Fin.val_injective).fintype_card_le_finrank
    rw [Fintype.card_fin, CayleyDickson.Tower.finrank_eq ℝ 3] at hcard
    norm_num at hcard
  have hker : iSup V ≤ LinearMap.ker D := by
    refine iSup_le fun i x hx => LinearMap.mem_ker.2 ?_
    by_cases hi : i = 0
    · refine hzero (i + d) ?_ _ (hD i x hx)
      rw [hi, zero_add]
      exact hd
    · rw [hzero i hi x hx, map_zero]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply]
  exact LinearMap.mem_ker.1 (hker (htop ▸ Submodule.mem_top))

/-- No uncurved A-infinity structure on the octonions, graded by `ℤ` with `m_1` of nonzero
degree `d`, has their product as `m_2`. -/
theorem false_of_uncurvedRelations_int (V : ℤ → Submodule ℝ (Tower ℝ 3)) (hind : iSupIndep V)
    (htop : iSup V = ⊤) (hmul : ∀ i j, ∀ a ∈ V i, ∀ b ∈ V j, a * b ∈ V (i + j))
    {σ : Tower ℝ 3 →ₗ[ℝ] Tower ℝ 3} (S : UncurvedRelations 3 σ) (d : ℤ) (hd : d ≠ 0)
    (hD : ∀ i, ∀ a ∈ V i, S.m1 a ∈ V (i + d)) : False :=
  S.m1_ne_zero (eq_zero_of_int_grading V hind htop hmul S.m1 d hd hD)

/-- For a grading of the octonions by `ℤ / 2`, given by an involutive automorphism `σ`, an odd
`m_1` that satisfies the signed Leibniz rule is `0`. -/
theorem m1_eq_zero_of_involution {σ : Tower ℝ 3 →ₗ[ℝ] Tower ℝ 3}
    (hσmul : ∀ a b, σ (a * b) = σ a * σ b) (hσ : ∀ a, σ (σ a) = a)
    (S : UncurvedRelations 3 σ) (hodd : ∀ a, σ (S.m1 a) = -S.m1 (σ a)) : S.m1 = 0 := by
  by_cases hid : ∀ a, σ a = a
  · refine LinearMap.ext fun a => ?_
    rw [LinearMap.zero_apply]
    apply eq_zero_of_eq_neg
    calc S.m1 a = σ (S.m1 a) := (hid _).symm
      _ = -S.m1 a := by rw [hodd, hid]
  obtain ⟨a0, ha0⟩ := not_forall.1 hid
  have h1 : σ 1 = 1 := by
    have h := hσmul 1 (σ 1)
    rw [one_mul, hσ, mul_one] at h
    exact h.symm
  have hD1 : S.m1 1 = 0 := by
    have h := S.arity_two 1 1
    rw [h1, mul_one, mul_one, one_mul] at h
    exact add_left_cancel (show S.m1 1 + S.m1 1 = S.m1 1 + 0 by rw [add_zero]; exact h.symm)
  -- `W` is the odd part and `E` the even part of the grading.
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ (Tower ℝ 3), ∀ x, x ∈ W ↔ σ x = -x :=
    ⟨LinearMap.ker (σ + LinearMap.id), fun x => by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]⟩
  obtain ⟨E, hE⟩ : ∃ E : Submodule ℝ (Tower ℝ 3), ∀ x, x ∈ E ↔ σ x = x :=
    ⟨LinearMap.ker (σ - LinearMap.id), fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]⟩
  have hevenpart : ∀ x : Tower ℝ 3, (2 : ℝ)⁻¹ • (x + σ x) ∈ E := fun x =>
    (hE _).2 (by rw [map_smul, map_add, hσ, add_comm])
  have hoddpart : ∀ x : Tower ℝ 3, (2 : ℝ)⁻¹ • (x - σ x) ∈ W := fun x =>
    (hW _).2 (by rw [map_smul, map_sub, hσ, ← smul_neg, neg_sub])
  have hsplit : ∀ x : Tower ℝ 3, (2 : ℝ)⁻¹ • (x + σ x) + (2 : ℝ)⁻¹ • (x - σ x) = x :=
    fun x => by module
  obtain ⟨u0, hu0W, hu00⟩ : ∃ u ∈ W, u ≠ 0 := by
    refine ⟨a0 - σ a0, (hW _).2 ?_, sub_ne_zero.2 (Ne.symm ha0)⟩
    rw [map_sub, hσ, neg_sub]
  have hu0 : σ u0 = -u0 := (hW _).1 hu0W
  -- Left multiplication by `u0` exchanges the two parts, so both have dimension four.
  have hEW : ∀ x ∈ E, mulLeft ℝ 3 u0 x ∈ W := fun x hx =>
    (hW _).2 (by rw [mulLeft_apply, hσmul, hu0, (hE _).1 hx, neg_mul])
  have hWE : ∀ x ∈ W, mulLeft ℝ 3 u0 x ∈ E := fun x hx =>
    (hE _).2 (by rw [mulLeft_apply, hσmul, hu0, (hW _).1 hx, neg_mul_neg])
  have hinjEW : Function.Injective ((mulLeft ℝ 3 u0).restrict hEW) := fun a b hab =>
    Subtype.ext (sub_eq_zero.1 (eq_zero_of_mul_eq_zero_octonion hu00
      (by rw [mul_sub, sub_eq_zero]; exact congrArg Subtype.val hab)))
  have hinjWE : Function.Injective ((mulLeft ℝ 3 u0).restrict hWE) := fun a b hab =>
    Subtype.ext (sub_eq_zero.1 (eq_zero_of_mul_eq_zero_octonion hu00
      (by rw [mul_sub, sub_eq_zero]; exact congrArg Subtype.val hab)))
  have hleEW := LinearMap.finrank_le_finrank_of_injective hinjEW
  have hleWE := LinearMap.finrank_le_finrank_of_injective hinjWE
  have hcompl : IsCompl E W := by
    refine ⟨Submodule.disjoint_def.2 fun x hxE hxW => ?_,
      codisjoint_iff.2 (eq_top_iff.2 fun x _ =>
        Submodule.mem_sup.2 ⟨_, hevenpart x, _, hoddpart x, hsplit x⟩)⟩
    exact eq_zero_of_eq_neg (((hE _).1 hxE).symm.trans ((hW _).1 hxW))
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [CayleyDickson.Tower.finrank_eq ℝ 3] at hsum
  norm_num at hsum
  have hE4 : Module.finrank ℝ E = 4 := by omega
  have hW4 : Module.finrank ℝ W = 4 := by omega
  -- Odd elements are pure.
  have hre : ∀ u ∈ W, re 3 u = 0 := by
    intro u huW
    by_cases hu0' : u = 0
    · rw [hu0', re_zero]
    have hu : σ u = -u := (hW _).1 huW
    have hsq := mul_self_eq_smul_sub u
    have hfix : σ (u * u) = u * u := by rw [hσmul, hu, neg_mul_neg]
    have h' := congrArg σ hsq
    rw [hfix, map_sub, map_smul, map_smul, hu, h1, hsq] at h'
    have h4 : (4 * re 3 u) • u = 0 :=
      calc (4 * re 3 u) • u
          = ((2 * re 3 u) • u - dot 3 u u • (1 : Tower ℝ 3))
              - ((2 * re 3 u) • -u - dot 3 u u • (1 : Tower ℝ 3)) := by module
        _ = 0 := sub_eq_zero.2 h'
    have h5 := (smul_eq_zero.1 h4).resolve_right hu0'
    linarith
  -- The value of `m_1` on an odd element is a scalar.
  have hscalar : ∀ u ∈ W, ∃ l : ℝ, S.m1 u = l • (1 : Tower ℝ 3) := by
    intro u huW
    by_cases hu0' : u = 0
    · exact ⟨0, by rw [hu0', map_zero, zero_smul]⟩
    have hu : σ u = -u := (hW _).1 huW
    have hure : re 3 u = 0 := hre u huW
    have heven : σ (S.m1 u) = S.m1 u := by rw [hodd, hu, map_neg, neg_neg]
    have hcomm : S.m1 u * u = u * S.m1 u := by
      have h := S.arity_two u u
      rw [mul_self_of_re_eq_zero hure, map_neg, map_smul, hD1, smul_zero, neg_zero, hu,
        neg_mul] at h
      exact add_neg_eq_zero.1 h.symm
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = re 3 (S.m1 u) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : Tower ℝ 3, q = S.m1 u - r • (1 : Tower ℝ 3) := ⟨_, rfl⟩
    have hqre : re 3 q = 0 := by rw [hq, re_sub, re_smul, re_one, mul_one, hr, sub_self]
    have hqcomm : q * u = u * q := by
      rw [hq, sub_mul, mul_sub, smul_mul_assoc', mul_smul_comm', one_mul, mul_one, hcomm]
    have hqu : q * u = -(dot 3 q u • (1 : Tower ℝ 3)) := by
      have h2 : (2 : ℝ) • (q * u) = (2 : ℝ) • (-(dot 3 q u • (1 : Tower ℝ 3))) := by
        rw [two_smul]
        nth_rewrite 2 [hqcomm]
        rw [mul_add_mul_of_pure hqre hure]
        module
      exact smul_right_injective (Tower ℝ 3) (two_ne_zero' ℝ) h2
    have hqn : dot 3 u u • q = dot 3 q u • u := by
      have h3 := right_alternative_three u q
      rw [hqu, mul_self_of_re_eq_zero hure, neg_mul, smul_mul_assoc', one_mul, mul_neg,
        mul_smul_comm', mul_one] at h3
      exact (neg_inj.1 h3).symm
    have hne : dot 3 u u ≠ 0 := dot_self_ne_zero mul_self_nonneg hu0'
    have hqu' : q = ((dot 3 u u)⁻¹ * dot 3 q u) • u := by
      rw [mul_smul, ← hqn, inv_smul_smul₀ hne]
    have hq0 : q = 0 := by
      apply eq_zero_of_eq_neg
      have hqeven : σ q = q := by rw [hq, map_sub, map_smul, heven, h1]
      have hqodd : σ q = -q := by
        obtain ⟨c, hc⟩ : ∃ c : ℝ, q = c • u := ⟨_, hqu'⟩
        rw [hc, map_smul, hu, smul_neg]
      exact hqeven.symm.trans hqodd
    refine ⟨r, sub_eq_zero.1 ?_⟩
    rw [← hq]
    exact hq0
  -- Two independent odd elements lie in the kernel of `m_1`.
  obtain ⟨f, hf⟩ : ∃ f : W →ₗ[ℝ] Tower ℝ 3, ∀ w : W, f w = S.m1 w :=
    ⟨S.m1.domRestrict W, fun _ => rfl⟩
  have hrange : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    have hle : LinearMap.range f ≤ ℝ ∙ (1 : Tower ℝ 3) := by
      rintro _ ⟨w, rfl⟩
      obtain ⟨l, hl⟩ := hscalar w w.2
      rw [hf]
      exact Submodule.mem_span_singleton.2 ⟨l, hl.symm⟩
    exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton octonion_one_ne_zero)
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hker : 3 ≤ Module.finrank ℝ (LinearMap.ker f) := by omega
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ LinearMap.ker f, p ≠ 0 := by
    refine (Submodule.ne_bot_iff _).1 fun h => ?_
    rw [h, finrank_bot] at hker
    omega
  obtain ⟨p', hp', hpp'⟩ : ∃ p' ∈ LinearMap.ker f, p' ∉ ℝ ∙ p := by
    by_contra h
    push Not at h
    have hle : LinearMap.ker f ≤ ℝ ∙ p := fun y hy => h y hy
    have h2 := (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hp0)
    omega
  -- `m_1` vanishes on the even part.
  have hDE : ∀ a ∈ E, S.m1 a = 0 := by
    intro a haE
    have key : ∀ u : W, u ∈ LinearMap.ker f → u ≠ 0 →
        ∃ c : ℝ, S.m1 a = c • (u : Tower ℝ 3) := by
      intro u hu hu0'
      have hDu : S.m1 u = 0 := (hf u).symm.trans (LinearMap.mem_ker.1 hu)
      have haw : a * (u : Tower ℝ 3) ∈ W :=
        (hW _).2 (by rw [hσmul, (hE _).1 haE, (hW _).1 u.2, mul_neg])
      obtain ⟨l, hl⟩ := hscalar _ haw
      rw [S.arity_two, hDu, mul_zero, add_zero] at hl
      have h3 := right_alternative_three (u : Tower ℝ 3) (S.m1 a)
      rw [hl, mul_self_of_re_eq_zero (hre _ u.2), smul_mul_assoc', one_mul, mul_neg,
        mul_smul_comm', mul_one] at h3
      have hne : dot 3 (u : Tower ℝ 3) u ≠ 0 :=
        dot_self_ne_zero mul_self_nonneg fun h => hu0' (Subtype.ext h)
      refine ⟨(dot 3 (u : Tower ℝ 3) u)⁻¹ * -l, ?_⟩
      rw [mul_smul, neg_smul, h3, neg_neg, inv_smul_smul₀ hne]
    obtain ⟨c, hc⟩ := key p hp hp0
    obtain ⟨c', hc'⟩ := key p' hp' fun h => hpp' (h ▸ Submodule.zero_mem _)
    by_cases h0 : c' = 0
    · rw [hc', h0, zero_smul]
    refine absurd (Submodule.mem_span_singleton.2 ⟨c'⁻¹ * c, Subtype.ext ?_⟩) hpp'
    rw [Submodule.coe_smul, mul_smul, ← hc, hc', inv_smul_smul₀ h0]
  -- `m_1` vanishes on the odd part.
  have hDW : ∀ u ∈ W, S.m1 u = 0 := by
    intro u huW
    have hnle : ¬E ≤ ℝ ∙ (1 : Tower ℝ 3) := fun h => by
      have h2 := (Submodule.finrank_mono h).trans_eq (finrank_span_singleton octonion_one_ne_zero)
      omega
    obtain ⟨a, haE, ha1⟩ : ∃ a ∈ E, a ∉ ℝ ∙ (1 : Tower ℝ 3) := by
      by_contra h
      exact hnle fun x hx => by_contra fun hx' => h ⟨x, hx, hx'⟩
    obtain ⟨l, hl⟩ := hscalar u huW
    have haw : a * u ∈ W := (hW _).2 (by rw [hσmul, (hE _).1 haE, (hW _).1 huW, mul_neg])
    obtain ⟨c, hc⟩ := hscalar _ haw
    rw [S.arity_two, hDE a haE, zero_mul, zero_add, (hE _).1 haE, hl, mul_smul_comm',
      mul_one] at hc
    by_cases h0 : l = 0
    · rw [hl, h0, zero_smul]
    refine absurd (Submodule.mem_span_singleton.2 ⟨l⁻¹ * c, ?_⟩) ha1
    rw [mul_smul, ← hc, inv_smul_smul₀ h0]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply, ← hsplit x, map_add, hDE _ (hevenpart x), hDW _ (hoddpart x),
    add_zero]

/-- No uncurved A-infinity structure on the octonions, graded by `ℤ / 2`, has their product as
`m_2`. -/
theorem false_of_uncurvedRelations_involution {σ : Tower ℝ 3 →ₗ[ℝ] Tower ℝ 3}
    (hσmul : ∀ a b, σ (a * b) = σ a * σ b) (hσ : ∀ a, σ (σ a) = a)
    (S : UncurvedRelations 3 σ) (hodd : ∀ a, σ (S.m1 a) = -S.m1 (σ a)) : False :=
  S.m1_ne_zero (m1_eq_zero_of_involution hσmul hσ S hodd)

end Tower

end CayleyDickson
