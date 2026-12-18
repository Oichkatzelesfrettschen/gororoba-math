/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OctonionCoordinates
public import GororobaMath.CayleyDickson.MorenoTopology

/-!
# One octonion rotation for every quaternion copy

Every real automorphism of level 3 + n moves the quaternion block copies
by the derivation kernels of `QuaternionClassification`. Intersecting two
copies through one imaginary unit isolates a complex line, and the copies
over two orthogonal units force a common coefficient. The result is a
single octonion automorphism `g` and a single unit coefficient `θ` with
`σ (iota z) = lift g (tens z θ)` for every pure octonion `z`, and
`coeffMul θ θ = θ`. The tower doubles by
`mk a b * mk c d = mk (a * c - star d * b) (d * a + b * star c)` (`Tower.mk_mul_mk`).
-/

@[expose] public section
noncomputable section
namespace CayleyDickson.Tower.Coordinates
open Symmetry QuaternionPair

/-! ## Lifting octonion automorphisms -/

/-- The octonion automorphism acting on every octonion coordinate. -/
def lift (g : automorphisms 3) : (n : ℕ) → automorphisms (2 + n + 1)
  | 0 => g
  | n + 1 => (⟨diagonal (lift g n), diagonal_mul _⟩ : automorphisms (2 + n + 1 + 1))

theorem lift_mk (g : automorphisms 3) (n : ℕ) (x y : Lvl n) :
    (lift g (n + 1)).val (mk x y) = mk ((lift g n).val x) ((lift g n).val y) := rfl

theorem lift_tens (g : automorphisms 3) (z : O) : ∀ n (c : Tower ℝ n),
    (lift g n).val (tens n z c) = tens n (g.val z) c
  | 0, c => by
    change g.val (base c • z) = base c • g.val z
    rw [_root_.map_smul]
  | n + 1, ⟨a, b⟩ => by
    change mk ((lift g n).val (tens n z a)) ((lift g n).val (tens n z (star b))) =
      mk (tens n (g.val z) a) (tens n (g.val z) (star b))
    rw [lift_tens g z n, lift_tens g z n]

theorem lift_up (g : automorphisms 3) : ∀ n (c : Tower ℝ n), (lift g n).val (up n c) = up n c
  | 0, c => by
    change g.val (base c • (1 : O)) = base c • 1
    rw [_root_.map_smul, preserves_one]
  | n + 1, ⟨a, b⟩ => by
    change mk ((lift g n).val (up n a)) ((lift g n).val (up n b)) = mk (up n a) (up n b)
    rw [lift_up g n, lift_up g n]

theorem mem_blocks_lift (g : automorphisms 3) (S : Submodule ℝ O) : ∀ n (z : Lvl n),
    (lift g n).val z ∈ blocks (S.map g.val.toLinearMap) n ↔ z ∈ blocks S n
  | 0, z => by
    change g.val z ∈ S.map g.val.toLinearMap ↔ z ∈ S
    constructor
    · rintro ⟨w, hw, e⟩
      rwa [g.val.injective e] at hw
    · exact fun h => ⟨z, h, rfl⟩
  | n + 1, ⟨x, y⟩ => by
    change (lift g n).val x ∈ blocks _ n ∧ (lift g n).val y ∈ blocks _ n ↔
      x ∈ blocks S n ∧ y ∈ blocks S n
    rw [mem_blocks_lift g S n x, mem_blocks_lift g S n y]

theorem map_lift_blocks (g : automorphisms 3) (S : Submodule ℝ O) (n : ℕ) :
    (blocks S n).map (lift g n).val.toLinearMap = blocks (S.map g.val.toLinearMap) n := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_blocks_lift g S n w).mpr hw
  · intro hz
    refine ⟨(lift g n).val.symm z, ?_, (lift g n).val.apply_symm_apply z⟩
    exact (mem_blocks_lift g S n _).mp (by rw [LinearEquiv.apply_symm_apply]; exact hz)

/-! ## Octonion automorphisms from a quaternion pair and a perpendicular unit -/

/-- Jacobson's construction: send the standard quaternion pair to `(a, b)` and the
octonion doubling unit to `c`. -/
def extendAut {a b c : O} (h : QuaternionPair a b) (hc : c ∈ perp a b) (n : dot 3 c c = 1) :
    automorphisms 3 :=
  let L : O →ₗ[ℝ] O :=
    { toFun := ComplexAxis.Moreno.extend a b c
      map_add' := by intros; simp only [ComplexAxis.Moreno.extend, _root_.map_add, add_mul]; abel
      map_smul' := by intros; simp only [ComplexAxis.Moreno.extend, _root_.map_smul,
        smul_mul_assoc', RingHom.id_apply, smul_add] }
  have one : L 1 = 1 := by
    change embed a b 1 + embed a b 0 * c = 1
    rw [embed_one, _root_.map_zero, zero_mul, add_zero]
  have mul (x y : O) : L (x * y) = L x * L y := ComplexAxis.Moreno.extend_mul h hc n x y
  ⟨LinearEquiv.ofInjectiveEndo L (ComplexAxis.Moreno.mono L one mul), mul⟩

theorem extendAut_mk {a b c : O} (h : QuaternionPair a b) (hc : c ∈ perp a b)
    (n : dot 3 c c = 1) (u : Tower ℝ 2) : (extendAut h hc n).val (mk u 0) = embed a b u := by
  change embed a b u + embed a b 0 * c = embed a b u
  rw [_root_.map_zero, zero_mul, add_zero]

/-- The standard quaternion copy, the first half of the octonions. -/
def standard : Submodule ℝ O :=
  LinearMap.range
    { toFun := fun u : Tower ℝ 2 => (mk u 0 : O)
      map_add' := fun u v => by rw [add_mk, add_zero]
      map_smul' := fun r u => by rw [RingHom.id_apply, smul_mk, smul_zero] : Tower ℝ 2 →ₗ[ℝ] O }

theorem map_standard {a b c : O} (h : QuaternionPair a b) (hc : c ∈ perp a b)
    (n : dot 3 c c = 1) :
    standard.map (extendAut h hc n).val.toLinearMap = LinearMap.range (embed a b) := by
  ext z
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (extendAut_mk h hc n u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨mk u 0, ⟨u, rfl⟩, extendAut_mk h hc n u⟩

theorem mem_blocks_standard : ∀ n (z : Lvl n),
    z ∈ blocks standard n ↔ ∃ x, quaternionInsertion ℝ n x = z
  | 0, z => by
    change z ∈ standard ↔ ∃ x : Tower ℝ 2, mk x 0 = z
    rfl
  | n + 1, ⟨x, y⟩ => by
    change (x ∈ blocks standard n ∧ y ∈ blocks standard n) ↔
      ∃ w, quaternionInsertion ℝ (n + 1) w = mk x y
    rw [mem_blocks_standard n x, mem_blocks_standard n y]
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      exact ⟨mk a b, rfl⟩
    · rintro ⟨⟨a, b⟩, h⟩
      change mk (quaternionInsertion ℝ n a) (quaternionInsertion ℝ n b) = mk x y at h
      obtain ⟨rfl, rfl⟩ := mk_inj.mp h
      exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

theorem quaternionBlocks_iff (a b : O) : ∀ n (z : Lvl n),
    quaternionBlocks a b n z ↔ z ∈ blocks (LinearMap.range (embed a b)) n
  | 0, _ => Iff.rfl
  | n + 1, ⟨x, y⟩ => by
    change quaternionBlocks a b n x ∧ quaternionBlocks a b n y ↔ _ ∧ _
    rw [quaternionBlocks_iff a b n x, quaternionBlocks_iff a b n y]
    exact Iff.rfl

/-- Every automorphism sends the standard block copy to the block copy of a quaternion pair. -/
theorem exists_map_standard {n : ℕ} (σ : automorphisms (2 + n + 1)) :
    ∃ a b : O, QuaternionPair a b ∧
      (blocks standard n).map σ.val.toLinearMap = blocks (LinearMap.range (embed a b)) n := by
  obtain ⟨a, b, hab, h⟩ := exists_quaternionPair_image_eq_blocks n σ.val σ.property
  refine ⟨a, b, hab, ?_⟩
  ext z
  rw [← quaternionBlocks_iff, ← h]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_blocks_standard n w).mp hw
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (mem_blocks_standard n _).mpr ⟨x, rfl⟩, rfl⟩

theorem exists_map_image {n : ℕ} (σ : automorphisms (2 + n + 1)) (g : automorphisms 3) :
    ∃ a b : O, QuaternionPair a b ∧
      (blocks (standard.map g.val.toLinearMap) n).map σ.val.toLinearMap =
        blocks (LinearMap.range (embed a b)) n := by
  obtain ⟨a, b, hab, h⟩ := exists_map_standard (σ * lift g n)
  refine ⟨a, b, hab, ?_⟩
  rw [← h, ← map_lift_blocks]
  exact (Submodule.map_comp ((lift g n).val.toLinearMap) σ.val.toLinearMap _).symm

/-! ## Complex lines -/

/-- The complex line through an octonion. -/
def line (v : O) : Submodule ℝ O := ℝ ∙ (1 : O) ⊔ ℝ ∙ v

theorem mem_line {v z : O} : z ∈ line v ↔ ∃ r s : ℝ, r • (1 : O) + s • v = z := by
  unfold line
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, h₁, _, h₂, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp h₁
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp h₂
    exact ⟨r, s, rfl⟩
  · rintro ⟨r, s, rfl⟩
    exact ⟨_, Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _), _,
      Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _), rfl⟩

theorem one_mem_line (v : O) : (1 : O) ∈ line v :=
  mem_line.mpr ⟨1, 0, by rw [one_smul, zero_smul, add_zero]⟩

theorem self_mem_line (v : O) : v ∈ line v :=
  mem_line.mpr ⟨0, 1, by rw [one_smul, zero_smul, zero_add]⟩

private theorem hsq : ∀ t : ℝ, 0 ≤ t * t := fun t => mul_self_nonneg t

theorem one_ne_zero' : (1 : O) ≠ 0 := by
  intro h
  have d := congrArg (re 3) h
  rw [re_one, re_zero] at d
  exact one_ne_zero d

/-- A nonzero vector of any level rescales to a unit. -/
theorem exists_normalize {k : ℕ} {w : Tower ℝ k} (hw : w ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ dot k (t⁻¹ • w) (t⁻¹ • w) = 1 := by
  have hpos : 0 < dot k w w :=
    lt_of_le_of_ne (dot_self_nonneg hsq k w) (Ne.symm (dot_self_ne_zero hsq hw))
  obtain ⟨t, ht, hd⟩ : ∃ t : ℝ, 0 < t ∧ dot k w w = t * t :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hpos, (Real.mul_self_sqrt hpos.le).symm⟩
  refine ⟨t, ht, ?_⟩
  rw [dot_smul_left, dot_smul_right, hd]
  field_simp

theorem finrank_line {v : O} (hv : re 3 v = 0) (hn : dot 3 v v = 1) :
    Module.finrank ℝ (line v) = 2 := by
  have h1 : (1 : O) ≠ 0 := one_ne_zero'
  have hv0 : v ≠ 0 := by rintro rfl; rw [dot_zero_left] at hn; exact zero_ne_one hn
  have hi : ℝ ∙ (1 : O) ⊓ ℝ ∙ v = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := And.intro (Submodule.mem_span_singleton.mp hz.1)
      (Submodule.mem_span_singleton.mp hz.2)
    have d : dot 3 (s • v) 1 = dot 3 (r • (1 : O)) 1 := by rw [hs]
    simp only [dot_one_right, re_smul, hv, re_one, mul_zero, mul_one] at d
    rw [← d, zero_smul]
    exact Submodule.zero_mem _
  have e := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (1 : O)) (ℝ ∙ v)
  rw [hi, finrank_bot, finrank_span_singleton h1, finrank_span_singleton hv0, add_zero] at e
  exact e

/-- A two-dimensional subspace through `1` is the complex line of a pure unit. -/
theorem exists_line_eq {S : Submodule ℝ O} (h2 : Module.finrank ℝ S = 2) (h1 : (1 : O) ∈ S) :
    ∃ v, re 3 v = 0 ∧ dot 3 v v = 1 ∧ S = line v := by
  obtain ⟨P, hP, hPre⟩ : ∃ P : Submodule ℝ O, 7 ≤ Module.finrank ℝ P ∧ ∀ w ∈ P, re 3 w = 0 := by
    have r := LinearMap.finrank_range_add_finrank_ker (dotLin 3 (1 : O))
    have hr := Submodule.finrank_le (LinearMap.range (dotLin 3 (1 : O)))
    rw [Module.finrank_self] at hr
    rw [finrank_eq] at r
    norm_num at r
    have hk : 7 ≤ Module.finrank ℝ (LinearMap.ker (dotLin 3 (1 : O))) := by omega
    exact ⟨_, hk, fun w hw => by rw [← dot_one_right]; exact hw⟩
  have hle := Submodule.finrank_sup_add_finrank_inf_eq S P
  have hsup := Submodule.finrank_le (S ⊔ P)
  rw [finrank_eq] at hsup
  norm_num at hsup
  have hpos : 0 < Module.finrank ℝ (S ⊓ P : Submodule ℝ O) := by omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hpos)
  have hre : re 3 w = 0 := hPre w hw.2
  obtain ⟨t, _, hn⟩ := exists_normalize hw0
  have hre' : re 3 (t⁻¹ • w) = 0 := by rw [re_smul, hre, mul_zero]
  refine ⟨t⁻¹ • w, hre', hn, ?_⟩
  have hl : line (t⁻¹ • w) ≤ S := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h1)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.smul_mem _ _ hw.1))
  refine (Submodule.eq_of_le_of_finrank_eq hl ?_).symm
  rw [h2, finrank_line hre' hn]

theorem line_inf {v w : O} (hv : re 3 v = 0) (hvn : dot 3 v v = 1) (hw : re 3 w = 0)
    (hwn : dot 3 w w = 1) (hne : line v ≠ line w) : line v ⊓ line w = ℝ ∙ (1 : O) := by
  have hlt : line v ⊓ line w < line v := by
    refine lt_of_le_of_ne inf_le_left (fun e => hne ?_)
    have hle : line v ≤ line w := by rw [← e]; exact inf_le_right
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_line hv hvn, finrank_line hw hwn])
  have hf := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_line hv hvn] at hf
  have h1 : ℝ ∙ (1 : O) ≤ line v ⊓ line w :=
    le_inf le_sup_left le_sup_left
  refine (Submodule.eq_of_le_of_finrank_le h1 ?_).symm
  rw [finrank_span_singleton one_ne_zero']
  omega

/-! ## Units perpendicular to finitely many vectors -/

theorem exists_unit_of_finrank_pos {S : Submodule ℝ O} (h : 0 < Module.finrank ℝ S) :
    ∃ u ∈ S, dot 3 u u = 1 := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp h)
  obtain ⟨t, _, hn⟩ := exists_normalize hw0
  exact ⟨t⁻¹ • w, Submodule.smul_mem _ _ hw, hn⟩

/-- The kernel of a linear map to a space of dimension `m < 8` contains a unit. -/
theorem exists_unit_ker {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (L : O →ₗ[ℝ] M) (h : Module.finrank ℝ M < 8) : ∃ u, L u = 0 ∧ dot 3 u u = 1 := by
  have r := LinearMap.finrank_range_add_finrank_ker L
  have hr := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_eq] at r
  obtain ⟨u, hu, hn⟩ := exists_unit_of_finrank_pos (S := LinearMap.ker L) (by norm_num at r; omega)
  exact ⟨u, hu, hn⟩

/-- Every pure unit extends to a quaternion pair with a unit perpendicular to its copy. -/
theorem exists_frame {x : O} (hx : re 3 x = 0) (hxn : dot 3 x x = 1) :
    ∃ b c : O, QuaternionPair x b ∧ c ∈ perp x b ∧ dot 3 c c = 1 := by
  obtain ⟨b, hb, hbn⟩ := exists_unit_ker ((dotLin 3 (1 : O)).prod (dotLin 3 x))
    (by rw [Module.finrank_prod, Module.finrank_self]; norm_num)
  have hb1 : re 3 b = 0 := by rw [← dot_one_right]; exact congrArg Prod.fst hb
  have hbx : dot 3 x b = 0 := by rw [dot_comm]; exact congrArg Prod.snd hb
  have hp : QuaternionPair x b :=
    { left_pure := hx
      right_pure := hb1
      left_unit := hxn
      right_unit := hbn
      orthogonal := hbx
      left_repeat := by
        rw [left_alternative_three, mul_self_eq_neg_smul_of_re_eq_zero hx, hxn, one_smul,
          neg_mul, one_mul]
      right_repeat := by
        rw [right_alternative_three, mul_self_eq_neg_smul_of_re_eq_zero hb1, hbn, one_smul,
          mul_neg, mul_one] }
  obtain ⟨c, hc, hcn⟩ := exists_unit_ker ((dotLin 3 (axis x b 0)).prod ((dotLin 3 (axis x b 1)).prod
    ((dotLin 3 (axis x b 2)).prod (dotLin 3 (axis x b 3)))))
    (by simp only [Module.finrank_prod, Module.finrank_self]; norm_num)
  refine ⟨b, c, hp, mem_perp.mpr (fun i => ?_), hcn⟩
  have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases all with rfl | rfl | rfl | rfl
  · exact congrArg (fun p => p.1) hc
  · exact congrArg (fun p => p.2.1) hc
  · exact congrArg (fun p => p.2.2.1) hc
  · exact congrArg (fun p => p.2.2.2) hc

private theorem pair_of_perp {x b c : O} (h : QuaternionPair x b) (hc : c ∈ perp x b)
    (hcn : dot 3 c c = 1) : QuaternionPair x c := by
  have hc1 : re 3 c = 0 := by rw [← dot_one_right]; exact (mem_perp.mp hc) 0
  have hcx : dot 3 x c = 0 := by rw [dot_comm]; exact (mem_perp.mp hc) 1
  exact
    { left_pure := h.left_pure
      right_pure := hc1
      left_unit := h.left_unit
      right_unit := hcn
      orthogonal := hcx
      left_repeat := by
        rw [left_alternative_three, mul_self_eq_neg_smul_of_re_eq_zero h.left_pure, h.left_unit,
          one_smul, neg_mul, one_mul]
      right_repeat := by
        rw [right_alternative_three, mul_self_eq_neg_smul_of_re_eq_zero hc1, hcn, one_smul,
          mul_neg, mul_one] }

private theorem swap_perp {x b c : O} (h : QuaternionPair x b) (hc : c ∈ perp x b) :
    b ∈ perp x c := by
  have hp := mem_perp.mp hc
  refine mem_perp.mpr (fun i => ?_)
  have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases all with rfl | rfl | rfl | rfl
  · change dot 3 b 1 = 0
    rw [dot_one_right, h.right_pure]
  · change dot 3 b x = 0
    rw [dot_comm, h.orthogonal]
  · change dot 3 b c = 0
    rw [dot_comm]; exact hp 2
  · change dot 3 b (x * c) = 0
    rw [dot_comm, dot_mul_left_of_star_eq_neg (star_eq_neg_of_re_eq_zero h.left_pure),
      dot_comm, neg_eq_zero, dot_comm]
    exact hp 3

theorem range_inf_range {x b c : O} (h : QuaternionPair x b) (hc : c ∈ perp x b)
    (hcn : dot 3 c c = 1) :
    LinearMap.range (embed x b) ⊓ LinearMap.range (embed x c) = line x := by
  have h' := pair_of_perp h hc hcn
  have hb := swap_perp h hc
  have hxb : x * b ∈ perp x c := (h'.perp_stable ⟨e ℝ 2 1#2, by rw [embed_e]; rfl⟩ hb).1
  apply le_antisymm
  · rintro z ⟨⟨q, rfl⟩, hz⟩
    have c2 : (basis ℝ 2).repr q 2 = 0 := by
      rw [← h.coordinate q 2]
      change dot 3 (embed x b q) b = 0
      obtain ⟨p, hp⟩ := hz
      rw [← hp, dot_comm]; exact hb p
    have c3 : (basis ℝ 2).repr q 3 = 0 := by
      rw [← h.coordinate q 3]
      change dot 3 (embed x b q) (x * b) = 0
      obtain ⟨p, hp⟩ := hz
      rw [← hp, dot_comm]; exact hxb p
    refine mem_line.mpr ⟨(basis ℝ 2).repr q 0, (basis ℝ 2).repr q 1, ?_⟩
    conv_rhs => rw [← (basis ℝ 2).sum_repr q]
    rw [map_sum]
    simp only [_root_.map_smul, basis_apply, embed_e]
    have hu : (Finset.univ : Finset (BitVec 2)) = {0, 1, 2, 3} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, c2, c3]
    simp [axis]
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨⟨1, embed_one⟩, ⟨1, embed_one⟩⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨⟨e ℝ 2 1#2, by rw [embed_e]; rfl⟩, ⟨e ℝ 2 1#2, by rw [embed_e]; rfl⟩⟩)

/-! ## Images of complex lines under an automorphism -/

private theorem e_pure {i : BitVec 3} (hi : i ≠ 0) : re 3 (e ℝ 3 i) = 0 := by
  rw [← dot_one_right, ← e_zero (R := ℝ) 3, dot_e_e]
  exact ite_eq_right hi

private theorem e_unit (i : BitVec 3) : dot 3 (e ℝ 3 i) (e ℝ 3 i) = 1 := by
  rw [dot_e_e, ite_eq_left rfl]

private theorem e_orth : dot 3 (e ℝ 3 1#3) (e ℝ 3 2#3) = 0 := by
  rw [dot_e_e]
  exact ite_eq_right (by decide)

theorem line_ne {x y : O} (hy : re 3 y = 0) (hyn : dot 3 y y = 1) (h : dot 3 x y = 0) :
    line x ≠ line y := by
  intro e
  have hm : y ∈ line x := by rw [e]; exact self_mem_line y
  obtain ⟨r, s, hrs⟩ := mem_line.mp hm
  have d : dot 3 (r • (1 : O) + s • x) y = dot 3 y y := by rw [hrs]
  rw [dot_add_left, dot_smul_left, dot_smul_left, dot_one_left, hy, h, hyn] at d
  norm_num at d

theorem map_line {n : ℕ} (σ : automorphisms (2 + n + 1)) {x : O} (hx : re 3 x = 0)
    (hxn : dot 3 x x = 1) :
    ∃ v, re 3 v = 0 ∧ dot 3 v v = 1 ∧
      (blocks (line x) n).map σ.val.toLinearMap = blocks (line v) n := by
  obtain ⟨b, c, hp, hc, hcn⟩ := exists_frame hx hxn
  obtain ⟨a₁, b₁, -, e₁⟩ := exists_map_image σ (extendAut hp hc hcn)
  obtain ⟨a₂, b₂, -, e₂⟩ := exists_map_image σ
    (extendAut (pair_of_perp hp hc hcn) (swap_perp hp hc) hp.right_unit)
  rw [map_standard] at e₁
  rw [map_standard] at e₂
  have key : (blocks (line x) n).map σ.val.toLinearMap =
      blocks (LinearMap.range (embed a₁ b₁) ⊓ LinearMap.range (embed a₂ b₂)) n := by
    rw [← range_inf_range hp hc hcn, blocks_inf, Submodule.map_inf _ σ.val.injective, e₁, e₂,
      blocks_inf]
  have h2 : Module.finrank ℝ
      (LinearMap.range (embed a₁ b₁) ⊓ LinearMap.range (embed a₂ b₂) : Submodule ℝ O) = 2 := by
    have f := LinearEquiv.finrank_map_eq σ.val (blocks (line x) n)
    rw [key, finrank_blocks, finrank_blocks, finrank_line hx hxn] at f
    exact Nat.eq_of_mul_eq_mul_left (by positivity) f
  have h1 : (1 : O) ∈ LinearMap.range (embed a₁ b₁) ⊓ LinearMap.range (embed a₂ b₂) :=
    ⟨⟨1, embed_one⟩, ⟨1, embed_one⟩⟩
  obtain ⟨v, hv, hvn, e⟩ := exists_line_eq h2 h1
  exact ⟨v, hv, hvn, key.trans (by rw [e])⟩

/-- An automorphism maps the real block copy, the image of `up`, onto itself. -/
theorem map_blocks_one {n : ℕ} (σ : automorphisms (2 + n + 1)) :
    (blocks (ℝ ∙ (1 : O)) n).map σ.val.toLinearMap = blocks (ℝ ∙ (1 : O)) n := by
  have h1 : (1#3 : BitVec 3) ≠ 0 := by decide
  have h2 : (2#3 : BitVec 3) ≠ 0 := by decide
  obtain ⟨v, hv, hvn, ev⟩ := map_line σ (e_pure h1) (e_unit _)
  obtain ⟨w, hw, hwn, ew⟩ := map_line σ (e_pure h2) (e_unit _)
  have ne : line v ≠ line w := by
    intro e
    apply line_ne (e_pure h2) (e_unit _) e_orth
    apply blocks_injective (n := n)
    apply Submodule.map_injective_of_injective (f := σ.val.toLinearMap) σ.val.injective
    rw [ev, ew, e]
  have hl := line_inf (e_pure h1) (e_unit _) (e_pure h2) (e_unit _)
    (line_ne (e_pure h2) (e_unit _) e_orth)
  calc (blocks (ℝ ∙ (1 : O)) n).map σ.val.toLinearMap
      = (blocks (line (e ℝ 3 1#3) ⊓ line (e ℝ 3 2#3)) n).map σ.val.toLinearMap := by
        rw [hl]
    _ = blocks (ℝ ∙ (1 : O)) n := by
        rw [blocks_inf, Submodule.map_inf _ σ.val.injective, ev, ew, ← blocks_inf,
          line_inf hv hvn hw hwn ne]

/-- The image of a pure octonion unit is a pure unit times a unit coefficient. -/
theorem map_iota {n : ℕ} (σ : automorphisms (2 + n + 1)) {x : O} (hx : re 3 x = 0)
    (hxn : dot 3 x x = 1) :
    ∃ v c, re 3 v = 0 ∧ dot 3 v v = 1 ∧ dot n c c = 1 ∧
      (blocks (line x) n).map σ.val.toLinearMap = blocks (line v) n ∧
      σ.val (iota n x) = tens n v c := by
  obtain ⟨v, hv, hvn, ev⟩ := map_line σ hx hxn
  have mem : σ.val (iota n x) ∈ blocks (line v) n := by
    rw [← ev]
    exact ⟨iota n x, (mem_blocks_iota x n).mpr (self_mem_line x), rfl⟩
  unfold line at mem
  rw [blocks_sup] at mem
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.mp mem
  obtain ⟨d, rfl⟩ := (mem_blocks_one_iff n y).mp hy
  obtain ⟨c, rfl⟩ := (mem_blocks_span_iff v n z).mp hz
  have perp : dot (2 + n + 1) (σ.val (iota n x)) (up n d) = 0 := by
    have hu : up n d ∈ (blocks (ℝ ∙ (1 : O)) n).map σ.val.toLinearMap := by
      rw [map_blocks_one]; exact (mem_blocks_one_iff n _).mpr ⟨d, rfl⟩
    obtain ⟨u, hu, eu⟩ := hu
    obtain ⟨d', rfl⟩ := (mem_blocks_one_iff n u).mp hu
    rw [← eu]
    change dot _ (σ.val (iota n x)) (σ.val (up n d')) = 0
    rw [preserves_dot, ← tens_one_right, dot_tens_up hx]
  have hd : d = 0 := by
    rw [← e, dot_add_left, dot_tens_up hv, add_zero, dot_up] at perp
    exact eq_zero_of_dot_self_eq_zero hsq perp
  rw [hd, up_zero, zero_add] at e
  have hc : dot n c c = 1 := by
    have t := preserves_dot σ (iota n x) (iota n x)
    rw [← e, dot_tens, hvn, one_mul, dot_iota, hxn] at t
    exact t
  exact ⟨v, c, hv, hvn, hc, ev, e.symm⟩

/-- Orthogonal pure units carry coefficients that agree up to sign. -/
theorem coeff_sign {n : ℕ} (σ : automorphisms (2 + n + 1)) {x y v w : O} {c d : Tower ℝ n}
    (hx : re 3 x = 0) (hy : re 3 y = 0) (hyn : dot 3 y y = 1) (hxy : dot 3 x y = 0)
    (ev : (blocks (line x) n).map σ.val.toLinearMap = blocks (line v) n)
    (ew : (blocks (line y) n).map σ.val.toLinearMap = blocks (line w) n)
    (hv : re 3 v = 0) (hvn : dot 3 v v = 1) (hw : re 3 w = 0) (hwn : dot 3 w w = 1)
    (hc : dot n c c = 1) (hd : dot n d d = 1)
    (sx : σ.val (iota n x) = tens n v c) (sy : σ.val (iota n y) = tens n w d)
    (hxn : dot 3 x x = 1) : c = d ∨ c = -d := by
  have ne : line v ≠ line w := by
    intro e
    apply line_ne hy hyn hxy
    apply blocks_injective (n := n)
    apply Submodule.map_injective_of_injective (f := σ.val.toLinearMap) σ.val.injective
    rw [ev, ew, e]
  have hD : 1 - dot 3 v w * dot 3 v w ≠ 0 := by
    intro h0
    apply ne
    have hz : v - dot 3 v w • w = 0 := by
      apply eq_zero_of_dot_self_eq_zero hsq
      simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, hvn, hwn,
        dot_comm 3 w v]
      linear_combination h0
    have hvw : v = dot 3 v w • w := sub_eq_zero.mp hz
    have hle : line v ≤ line w := sup_le le_sup_left
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (by rw [hvw]; exact Submodule.smul_mem _ _ (self_mem_line w)))
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_line hv hvn, finrank_line hw hwn])
  have hs : re 3 (x + y) = 0 := by rw [re_add, hx, hy, add_zero]
  have hs0 : x + y ≠ 0 := by
    intro h0
    have t : dot 3 (x + y) x = dot 3 0 x := by rw [h0]
    rw [dot_add_left, hxn, dot_comm 3 y x, hxy, dot_zero_left] at t
    norm_num at t
  obtain ⟨r, hr, hrn⟩ := exists_normalize hs0
  have hzs : re 3 (r⁻¹ • (x + y)) = 0 := by rw [re_smul, hs, mul_zero]
  obtain ⟨u, f, -, -, hf, -, sz⟩ := map_iota σ hzs hrn
  have sum : tens n (r • u) f = tens n v c + tens n w d := by
    rw [tens_smul_left, ← sz, iota_smul, _root_.map_smul, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul, iota_add, _root_.map_add, sx, sy]
  let D := 1 - dot 3 v w * dot 3 v w
  let p := D⁻¹ • (v - dot 3 v w • w)
  let q := D⁻¹ • (w - dot 3 v w • v)
  have vp : dot 3 v p = 1 := by
    simp only [p, D, dot_smul_right, dot_sub_right, hvn]
    exact inv_mul_cancel₀ hD
  have wp : dot 3 w p = 0 := by
    simp only [p, dot_smul_right, dot_sub_right, hwn, dot_comm 3 w v, mul_one, sub_self,
      mul_zero]
  have vq : dot 3 v q = 0 := by
    simp only [q, dot_smul_right, dot_sub_right, hvn, mul_one, sub_self, mul_zero]
  have wq : dot 3 w q = 1 := by
    simp only [q, D, dot_smul_right, dot_sub_right, hwn, dot_comm 3 w v]
    exact inv_mul_cancel₀ hD
  have cp := congrArg (coeffAt p n) sum
  rw [coeffAt_add, coeffAt_tens, coeffAt_tens, coeffAt_tens, vp, wp, one_smul, zero_smul,
    add_zero] at cp
  have cq := congrArg (coeffAt q n) sum
  rw [coeffAt_add, coeffAt_tens, coeffAt_tens, coeffAt_tens, vq, wq, one_smul, zero_smul,
    zero_add] at cq
  obtain ⟨α, hα⟩ : ∃ α, α = dot 3 (r • u) p := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = dot 3 (r • u) q := ⟨_, rfl⟩
  rw [← hα] at cp
  rw [← hβ] at cq
  subst cp cq
  have ha : α * α = 1 := by rw [← hc, dot_smul_left, dot_smul_right, hf, mul_one]
  have hb : β * β = 1 := by rw [← hd, dot_smul_left, dot_smul_right, hf, mul_one]
  rcases mul_self_eq_one_iff.mp ha with h | h <;> rcases mul_self_eq_one_iff.mp hb with h' | h' <;>
    subst h h'
  · left; rfl
  · right; rw [neg_smul, one_smul, neg_neg]
  · right; rw [neg_smul]
  · left; rfl

/-- One coefficient serves every pure unit. -/
theorem exists_coefficient {n : ℕ} (σ : automorphisms (2 + n + 1)) :
    ∃ θ : Tower ℝ n, dot n θ θ = 1 ∧ ∀ y, re 3 y = 0 → dot 3 y y = 1 →
      ∃ w, re 3 w = 0 ∧ dot 3 w w = 1 ∧ σ.val (iota n y) = tens n w θ := by
  have h1 : (1#3 : BitVec 3) ≠ 0 := by decide
  obtain ⟨v₁, θ, hv₁, hv₁n, hθ, ev₁, s₁⟩ := map_iota σ (e_pure h1) (e_unit _)
  refine ⟨θ, hθ, fun y hy hyn => ?_⟩
  obtain ⟨z, hz, hzn⟩ := exists_unit_ker
    ((dotLin 3 (1 : O)).prod ((dotLin 3 (e ℝ 3 1#3)).prod (dotLin 3 y)))
    (by simp only [Module.finrank_prod, Module.finrank_self]; norm_num)
  have hz1 : re 3 z = 0 := by rw [← dot_one_right]; exact congrArg Prod.fst hz
  have hze : dot 3 (e ℝ 3 1#3) z = 0 := by
    rw [dot_comm]; exact congrArg (fun p => p.2.1) hz
  have hzy : dot 3 z y = 0 := congrArg (fun p => p.2.2) hz
  obtain ⟨v₂, c₂, hv₂, hv₂n, hc₂, ev₂, s₂⟩ := map_iota σ hz1 hzn
  obtain ⟨v₃, c₃, hv₃, hv₃n, hc₃, ev₃, s₃⟩ := map_iota σ hy hyn
  have r₁ := coeff_sign σ (e_pure h1) hz1 hzn hze ev₁ ev₂ hv₁ hv₁n hv₂ hv₂n hθ hc₂ s₁ s₂
    (e_unit _)
  have r₂ := coeff_sign σ hz1 hy hyn hzy ev₂ ev₃ hv₂ hv₂n hv₃ hv₃n hc₂ hc₃ s₂ s₃ hzn
  have sign : c₃ = θ ∨ c₃ = -θ := by
    rcases r₁ with h | h <;> rcases r₂ with h' | h'
    · left; rw [h, h']
    · right; rw [h, h', neg_neg]
    · right; rw [h, h', neg_neg]
    · left; rw [h, h', neg_neg]
  rcases sign with h | h
  · exact ⟨v₃, hv₃, hv₃n, by rw [s₃, h]⟩
  · refine ⟨-v₃, ?_, ?_, ?_⟩
    · rw [← dot_one_right, dot_neg_left, dot_one_right, hv₃, neg_zero]
    · rw [dot_neg_left, dot_neg_right, neg_neg, hv₃n]
    · rw [s₃, h, tens_neg_right, tens_neg_left]

/-- A linear map of the octonions carries every pure image. -/
theorem exists_compatible_map {n : ℕ} (σ : automorphisms (2 + n + 1)) :
    ∃ (θ : Tower ℝ n) (V : O →ₗ[ℝ] O), dot n θ θ = 1 ∧
      ∀ z, re 3 z = 0 → re 3 (V z) = 0 ∧ σ.val (iota n z) = tens n (V z) θ := by
  obtain ⟨θ, hθ, hall⟩ := exists_coefficient σ
  let V : O →ₗ[ℝ] O := (pairWithL n θ).comp (σ.val.toLinearMap.comp (iotaL n))
  have unit (y : O) (hy : re 3 y = 0) (hyn : dot 3 y y = 1) :
      re 3 (V y) = 0 ∧ σ.val (iota n y) = tens n (V y) θ := by
    obtain ⟨w, hw, -, hs⟩ := hall y hy hyn
    have hV : V y = w := by
      change pairWith n θ (σ.val (iota n y)) = w
      rw [hs, pairWith_tens, hθ, one_smul]
    rw [hV]
    exact ⟨hw, hs⟩
  refine ⟨θ, V, hθ, fun z hz => ?_⟩
  by_cases h0 : z = 0
  · subst h0
    have i0 : iota n (0 : O) = 0 := (iotaL n).map_zero
    rw [_root_.map_zero, re_zero, tens_zero_left, i0, _root_.map_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨t, ht, hn⟩ := exists_normalize h0
    have hy : re 3 (t⁻¹ • z) = 0 := by rw [re_smul, hz, mul_zero]
    obtain ⟨h1, h2⟩ := unit _ hy hn
    have ez : z = t • (t⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [ez, _root_.map_smul, re_smul, h1, mul_zero, iota_smul, _root_.map_smul, h2,
      tens_smul_left]
    exact ⟨rfl, rfl⟩

/-- The coefficient is idempotent and the pure map is an isometry that respects
orthogonal products. -/
theorem exists_compatible_mul {n : ℕ} (σ : automorphisms (2 + n + 1)) :
    ∃ (θ : Tower ℝ n) (V : O →ₗ[ℝ] O), dot n θ θ = 1 ∧ coeffMul n θ θ = θ ∧
      (∀ z, re 3 z = 0 → re 3 (V z) = 0 ∧ σ.val (iota n z) = tens n (V z) θ) ∧
      (∀ x y, re 3 x = 0 → re 3 y = 0 → dot 3 (V x) (V y) = dot 3 x y) ∧
      (∀ x y, re 3 x = 0 → re 3 y = 0 → dot 3 x y = 0 → V (x * y) = V x * V y) := by
  obtain ⟨θ, V, hθ, hV⟩ := exists_compatible_map σ
  have hm : ∀ a b, σ.val (a * b) = σ.val a * σ.val b := σ.property
  have iso (x y : O) (hx : re 3 x = 0) (hy : re 3 y = 0) : dot 3 (V x) (V y) = dot 3 x y := by
    have t := preserves_dot σ (iota n x) (iota n y)
    rw [(hV x hx).2, (hV y hy).2, dot_tens, hθ, mul_one, dot_iota] at t
    exact t
  have pr (x y : O) (hx : re 3 x = 0) (hy : re 3 y = 0) (hxy : dot 3 x y = 0) :
      tens n (V (x * y)) θ = tens n (V x * V y) (coeffMul n θ θ) := by
    have hp : re 3 (x * y) = 0 := by rw [re_mul_of_re_eq_zero_left hx, hxy, neg_zero]
    rw [← (hV _ hp).2, iota_mul, hm, (hV x hx).2, (hV y hy).2]
    exact tens_mul_tens n (hV x hx).1 (hV y hy).1
      (mul_comm_neg_of_dot_eq_zero (hV x hx).1 (hV y hy).1 (by rw [iso x y hx hy, hxy])) θ θ
  have p1 := e_pure (show (1#3 : BitVec 3) ≠ 0 by decide)
  have p2 := e_pure (show (2#3 : BitVec 3) ≠ 0 by decide)
  obtain ⟨P, hP⟩ : ∃ P, P = V (e ℝ 3 1#3) * V (e ℝ 3 2#3) := ⟨_, rfl⟩
  have hPP : dot 3 P P = 1 := by
    rw [hP, dot_mul_self_of_le_three le_rfl, iso _ _ p1 p1, iso _ _ p2 p2, e_unit, e_unit, mul_one]
  have c := congrArg (coeffAt P n) (pr _ _ p1 p2 e_orth)
  rw [coeffAt_tens, coeffAt_tens, ← hP, hPP, one_smul] at c
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = dot 3 (V (e ℝ 3 1#3 * e ℝ 3 2#3)) P := ⟨_, rfl⟩
  rw [← hμ] at c
  have law (x y : O) (hx : re 3 x = 0) (hy : re 3 y = 0) (hxy : dot 3 x y = 0) :
      V (x * y) = μ • (V x * V y) := by
    have k := pr x y hx hy hxy
    rw [← c, tens_smul_right, ← tens_smul_left] at k
    have k' := congrArg (pairWith n θ) k
    rw [pairWith_tens, pairWith_tens, hθ, one_smul, one_smul] at k'
    exact k'
  have hμ2 : μ * μ = 1 := by
    have p12 : re 3 (e ℝ 3 1#3 * e ℝ 3 2#3) = 0 := by
      rw [re_mul_of_re_eq_zero_left p1, e_orth, neg_zero]
    have t := iso _ _ p12 p12
    rw [law _ _ p1 p2 e_orth, ← hP, dot_smul_left, dot_smul_right, hPP,
      dot_mul_self_of_le_three le_rfl, e_unit, e_unit, mul_one, mul_one] at t
    exact t
  rcases mul_self_eq_one_iff.mp hμ2 with h | h
  · refine ⟨θ, V, hθ, ?_, hV, iso, fun x y hx hy hxy => ?_⟩
    · rw [← c, h, one_smul]
    · rw [law x y hx hy hxy, h, one_smul]
  · refine ⟨-θ, -V, ?_, ?_, fun z hz => ⟨?_, ?_⟩, fun x y hx hy => ?_,
      fun x y hx hy hxy => ?_⟩
    · rw [dot_neg_left, dot_neg_right, neg_neg, hθ]
    · rw [coeffMul_neg_neg, ← c, h, neg_one_smul]
    · rw [LinearMap.neg_apply, ← dot_one_right, dot_neg_left, dot_one_right, (hV z hz).1,
        neg_zero]
    · rw [LinearMap.neg_apply, tens_neg_left, tens_neg_right, neg_neg]
      exact (hV z hz).2
    · rw [LinearMap.neg_apply, LinearMap.neg_apply, dot_neg_left, dot_neg_right, neg_neg]
      exact iso x y hx hy
    · rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, law x y hx hy hxy, h,
        neg_one_smul, neg_neg, neg_mul_neg]

/-- An isometry of the pure octonions that respects orthogonal products respects all
products, up to the real part. -/
theorem pure_mul (V : O →ₗ[ℝ] O) (hpure : ∀ z, re 3 z = 0 → re 3 (V z) = 0)
    (iso : ∀ x y, re 3 x = 0 → re 3 y = 0 → dot 3 (V x) (V y) = dot 3 x y)
    (law : ∀ x y, re 3 x = 0 → re 3 y = 0 → dot 3 x y = 0 → V (x * y) = V x * V y)
    {x y : O} (hx : re 3 x = 0) (hy : re 3 y = 0) :
    V (x * y + dot 3 x y • 1) = V x * V y + dot 3 x y • 1 := by
  by_cases h0 : x = 0
  · subst h0
    rw [zero_mul, dot_zero_left, zero_smul, add_zero, _root_.map_zero, zero_mul, add_zero]
  have hxx : dot 3 x x ≠ 0 := dot_self_ne_zero hsq h0
  obtain ⟨a, ha⟩ : ∃ a, a = dot 3 x y / dot 3 x x := ⟨_, rfl⟩
  have hy' : re 3 (y - a • x) = 0 := by rw [re_sub, re_smul, hx, hy, mul_zero, sub_zero]
  have hxy' : dot 3 x (y - a • x) = 0 := by
    rw [dot_sub_right, dot_smul_right, ha, div_mul_cancel₀ _ hxx, sub_self]
  have e1 : x * y + dot 3 x y • 1 = x * (y - a • x) := by
    rw [mul_sub, mul_smul_comm', mul_self_eq_neg_smul_of_re_eq_zero hx, smul_neg, smul_smul, ha,
      div_mul_cancel₀ _ hxx, sub_neg_eq_add]
  have e2 : V x * V y + dot 3 x y • 1 = V x * V (y - a • x) := by
    rw [_root_.map_sub, _root_.map_smul, mul_sub, mul_smul_comm',
      mul_self_eq_neg_smul_of_re_eq_zero (hpure x hx), iso x x hx hx, smul_neg, smul_smul, ha,
      div_mul_cancel₀ _ hxx, sub_neg_eq_add]
  rw [e1, e2, law x _ hx hy' hxy']

/-- **Compatible rotation.** Every automorphism of level `3 + n` agrees on the pure
octonion copy with one octonion automorphism acting coordinatewise, after the
coefficient `θ` replaces the unit. -/
theorem compatible_rotation {n : ℕ} (σ : automorphisms (2 + n + 1)) :
    ∃ (g : automorphisms 3) (θ : Tower ℝ n), dot n θ θ = 1 ∧ coeffMul n θ θ = θ ∧
      ∀ z, re 3 z = 0 → σ.val (iota n z) = (lift g n).val (tens n z θ) := by
  obtain ⟨θ, V, hθ, hμ, hV, iso, law⟩ := exists_compatible_mul σ
  have hpm (x y : O) (hx : re 3 x = 0) (hy : re 3 y = 0) :=
    pure_mul V (fun z hz => (hV z hz).1) iso law hx hy
  let R : O →ₗ[ℝ] O := (dotLin 3 (1 : O)).smulRight (1 : O)
  let G : O →ₗ[ℝ] O := R + V.comp (LinearMap.id - R)
  have hR (z : O) : R z = re 3 z • 1 := by
    change dot 3 z 1 • (1 : O) = _
    rw [dot_one_right]
  have split (a : ℝ) (x : O) (hx : re 3 x = 0) : G (a • 1 + x) = a • 1 + V x := by
    have hre : re 3 (a • (1 : O) + x) = a := by
      rw [re_add, re_smul, re_one, hx, mul_one, add_zero]
    change R (a • 1 + x) + V ((a • 1 + x) - R (a • 1 + x)) = _
    rw [hR, hre, add_sub_cancel_left]
  have pz (z : O) : re 3 (z - re 3 z • (1 : O)) = 0 := by
    rw [re_sub, re_smul, re_one, mul_one, sub_self]
  have dec (z : O) : z = re 3 z • (1 : O) + (z - re 3 z • 1) := by
    rw [add_sub_cancel]
  have one : G 1 = 1 := by
    have t := split 1 0 (re_zero 3)
    rw [one_smul, add_zero, _root_.map_zero, add_zero] at t
    exact t
  have mul (z w : O) : G (z * w) = G z * G w := by
    obtain ⟨a, x, hx, rfl⟩ : ∃ a x, re 3 x = 0 ∧ z = a • (1 : O) + x := ⟨_, _, pz z, dec z⟩
    obtain ⟨b, y, hy, rfl⟩ : ∃ b y, re 3 y = 0 ∧ w = b • (1 : O) + y := ⟨_, _, pz w, dec w⟩
    have e : (a • (1 : O) + x) * (b • 1 + y) =
        (a * b - dot 3 x y) • 1 + (a • y + b • x + (x * y + dot 3 x y • 1)) := by
      simp only [add_mul, mul_add, smul_mul_assoc', mul_smul_comm', one_mul, mul_one, smul_smul]
      module
    have hp : re 3 (a • y + b • x + (x * y + dot 3 x y • 1)) = 0 := by
      simp only [re_add, re_smul, re_mul_of_re_eq_zero_left hx, re_one, hx, hy]
      ring
    rw [e, split _ _ hp, split _ _ hx, split _ _ hy, _root_.map_add, _root_.map_add,
      _root_.map_smul, _root_.map_smul, hpm x y hx hy]
    simp only [add_mul, mul_add, smul_mul_assoc', mul_smul_comm', one_mul, mul_one, smul_smul]
    module
  have inj := ComplexAxis.Moreno.mono G one mul
  let g : automorphisms 3 := ⟨LinearEquiv.ofInjectiveEndo G inj, mul⟩
  refine ⟨g, θ, hθ, hμ, fun z hz => ?_⟩
  rw [lift_tens]
  have gz : g.val z = V z := by
    change G z = V z
    have t := split 0 z hz
    rw [zero_smul, zero_add, zero_add] at t
    exact t
  rw [gz]
  exact (hV z hz).2

end CayleyDickson.Tower.Coordinates
