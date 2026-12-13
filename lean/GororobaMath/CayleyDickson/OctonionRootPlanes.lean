/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DerivationRestriction
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Six rotation planes in octonion derivations

Each signed column sends input i to i XOR p. Composing two columns
adds their shifts by XOR. The two shift-one rotations act on each
pair of columns P,Q by [H,P] = −w Q and [H,Q] = w P. Thus P + i Q
has eigenvalue i w after scalar extension.
Table timings use Lean 4.35.0 with asynchronous elaboration disabled
and one #time measurement per declaration.
-/

@[expose] public section

namespace CayleyDickson.Tower.RootPlane

abbrev Index := BitVec 3

structure Column where
  shift : Index
  coeff : Index → ℤ

def bracket (a b : Column) : Column :=
  ⟨a.shift ^^^ b.shift, fun i =>
    b.coeff i * a.coeff (i ^^^ b.shift) - a.coeff i * b.coeff (i ^^^ a.shift)⟩

def rotation (p : Index) (u v : ℤ) : Column :=
  let a : Index := if p = 1 then 2 else 1
  let b : Index := if p.toNat < 4 then 4 else 2
  ⟨p, fun i => sign 3 p i *
    (if i = a ∨ i = p ^^^ a then u
     else if i = b ∨ i = p ^^^ b then v
     else if i = a ^^^ b ∨ i = p ^^^ (a ^^^ b) then -(u + v) else 0)⟩

def axis (t : Bool) := if t then rotation 1 0 1 else rotation 1 1 0

/-- The two entries of each weight are the speeds for the two axes. -/
def weight : Fin 6 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, 2)
  | 4 => (2, 1)
  | 5 => (-1, 1)

def speed (r : Fin 6) (t : Bool) := if t then (weight r).2 else (weight r).1

def plane (r : Fin 6) (q : Bool) : Column :=
  let p : Index := if r = 0 ∨ r = 3 then 2 else if r = 1 ∨ r = 4 then 4 else 6
  let c : ℤ := if q then -1 else 1
  let d := if r = 2 ∨ r = 3 ∨ r = 4 then -c else c
  rotation (if q then p ^^^ 1 else p) (if r < 3 then -2 * d else 0) d

def rule (a : Column) (i j : Index) : Prop :=
  sign 3 i j * a.coeff (i ^^^ j) =
    sign 3 (i ^^^ a.shift) j * a.coeff i + sign 3 i (j ^^^ a.shift) * a.coeff j

instance (a : Column) (i j : Index) : Decidable (rule a i j) := by unfold rule; infer_instance

/-- Two axes on 64 products each take 106 ms. -/
theorem axis_rule : ∀ t i j, rule (axis t) i j := by decide +kernel
/-- Twelve columns on 64 products each take 849 ms. -/
theorem plane_rule : ∀ r q i j, rule (plane r q) i j := by decide +kernel

variable (K : Type*) [Field K] [StarRing K] [TrivialStar K]

noncomputable def action (a : Column) : Module.End K (Tower K 3) :=
  (basis K 3).constr K fun i => a.coeff i • e K 3 (i ^^^ a.shift)

omit [TrivialStar K] in
theorem action_e (a : Column) (i : Index) :
    action K a (e K 3 i) = a.coeff i • e K 3 (i ^^^ a.shift) := by
  rw [← basis_apply, action, Module.Basis.constr_basis]

theorem action_mem (a : Column) (h : ∀ i j, rule a i j) :
    action K a ∈ derivationLie K 3 := by
  apply leibniz_of_leibniz_e
  intro i j
  rw [e_mul_e_sign, map_zsmul, action_e, action_e, action_e, smul_mul_assoc,
    mul_smul_comm, e_mul_e_sign, e_mul_e_sign]
  have hi : i ^^^ a.shift ^^^ j = i ^^^ j ^^^ a.shift := by
    rw [BitVec.xor_assoc, BitVec.xor_comm a.shift, ← BitVec.xor_assoc]
  rw [hi, ← BitVec.xor_assoc, smul_smul, smul_smul, smul_smul, ← add_smul]
  rw [mul_comm (a.coeff i), mul_comm (a.coeff j), h i j]

omit [TrivialStar K] in
theorem action_bracket (a b : Column) :
    ⁅action K a, action K b⁆ = action K (bracket a b) := by
  apply (basis K 3).ext
  intro i
  rw [basis_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply]
  rw [action_e, action_e, map_zsmul, map_zsmul, action_e, action_e,
    action_e, smul_smul, smul_smul, BitVec.xor_assoc, BitVec.xor_assoc,
    BitVec.xor_comm b.shift, ← sub_smul]
  rfl

def turn (r : Fin 6) (t q : Bool) : ℤ := if q then speed r t else -speed r t

/-- Six planes, two axes and two columns give 24 shifts and 192 entries in 215 ms. -/
theorem plane_turn : ∀ r t q,
    (bracket (axis t) (plane r q)).shift = (plane r (!q)).shift ∧
    ∀ i, (bracket (axis t) (plane r q)).coeff i =
      turn r t q * (plane r (!q)).coeff i := by
  decide +kernel

/-- Eight zero entries take 14 ms. -/
theorem axes_commute : ∀ i, (bracket (axis false) (axis true)).coeff i = 0 := by
  decide +kernel

noncomputable def H (t : Bool) : derivationLie K 3 :=
  ⟨action K (axis t), action_mem K _ (axis_rule t)⟩

noncomputable def X (r : Fin 6) (q : Bool) : derivationLie K 3 :=
  ⟨action K (plane r q), action_mem K _ (plane_rule r q)⟩

theorem lie_axes : ⁅H K false, H K true⁆ = 0 := by
  apply Subtype.ext
  change ⁅action K (axis false), action K (axis true)⁆ = (0 : Module.End K (Tower K 3))
  rw [action_bracket]
  apply (basis K 3).ext
  intro i
  rw [basis_apply, action_e, axes_commute, zero_smul, LinearMap.zero_apply]

theorem lie_turn (r : Fin 6) (t q : Bool) :
    ⁅H K t, X K r q⁆ = turn r t q • X K r (!q) := by
  apply Subtype.ext
  change ⁅action K (axis t), action K (plane r q)⁆ = turn r t q • action K (plane r (!q))
  rw [action_bracket]
  apply (basis K 3).ext
  intro i
  rw [basis_apply, action_e, LinearMap.smul_apply, action_e, smul_smul,
    (plane_turn r t q).1, (plane_turn r t q).2]

/-- Normalized coordinates of the coroot in the two axes. -/
def dual : Fin 6 → ℤ × ℤ
  | 0 => (2, -1)
  | 1 => (-1, 2)
  | 2 => (1, 1)
  | 3 => (0, 1)
  | 4 => (1, 0)
  | 5 => (-1, 1)

/-- Six shifts and 48 entries take 93 ms. -/
theorem coroot_columns : ∀ r,
    (bracket (plane r false) (plane r true)).shift = 1 ∧
    ∀ i, (bracket (plane r false) (plane r true)).coeff i =
      -2 * ((dual r).1 * (axis false).coeff i + (dual r).2 * (axis true).coeff i) := by
  decide +kernel

theorem lie_pair (r : Fin 6) :
    ⁅X K r false, X K r true⁆ =
      (-2 : ℤ) • ((dual r).1 • H K false + (dual r).2 • H K true) := by
  apply Subtype.ext
  change ⁅action K (plane r false), action K (plane r true)⁆ =
    (-2 : ℤ) • ((dual r).1 • action K (axis false) + (dual r).2 • action K (axis true))
  rw [action_bracket]
  apply (basis K 3).ext
  intro i
  simp only [basis_apply, action_e, LinearMap.smul_apply, LinearMap.add_apply,
    (coroot_columns r).1, (coroot_columns r).2, mul_smul, add_smul]
  rfl

open scoped TensorProduct
open LieAlgebra.ExtendScalars

abbrev ComplexLie := ℂ ⊗[ℝ] (derivationLie ℝ 3)

noncomputable def lift (x : derivationLie ℝ 3) : ComplexLie := (1 : ℂ) ⊗ₜ[ℝ] x

theorem lift_turn (r : Fin 6) (t q : Bool) :
    ⁅lift (H ℝ t), lift (X ℝ r q)⁆ = (turn r t q : ℂ) • lift (X ℝ r (!q)) := by
  rw [lift, lift, bracket_tmul, one_mul, lie_turn, Int.cast_smul_eq_zsmul,
    lift]
  exact map_zsmul (TensorProduct.mk ℝ ℂ (derivationLie ℝ 3) 1) _ _

noncomputable def vector (r : Fin 6) (z : ℂ) : ComplexLie :=
  lift (X ℝ r false) + z • lift (X ℝ r true)

theorem eigen (r : Fin 6) (t : Bool) {z : ℂ} (hz : z * z = -1) :
    ⁅lift (H ℝ t), vector r z⁆ = (z * speed r t) • vector r z := by
  unfold vector
  have expand (u v w : ComplexLie) : ⁅u, v + z • w⁆ = ⁅u, v⁆ + z • ⁅u, w⁆ := by
    exact (lie_add u v (z • w)).trans (congrArg (⁅u, v⁆ + ·) (lie_smul z u w))
  rw [expand, lift_turn r t false, lift_turn r t true]
  simp only [turn, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Int.cast_neg]
  rw [smul_add, smul_smul, smul_smul, mul_right_comm z, hz, neg_one_mul, add_comm]

/-- Six searches over eight input indices take 17 ms. -/
theorem plane_detected : ∀ r, ∃ i, (plane r false).coeff i ≠ 0 := by decide +kernel

theorem vector_ne (r : Fin 6) {z : ℂ} (hz : z.re = 0) : vector r z ≠ 0 := by
  intro h
  let f := (TensorProduct.lid ℝ (derivationLie ℝ 3)).toLinearMap.comp
    (TensorProduct.map Complex.reLm (LinearMap.id : derivationLie ℝ 3 →ₗ[ℝ] derivationLie ℝ 3))
  have h0 := congrArg f h
  have hx : X ℝ r false = 0 := by
    simpa [vector, lift, f, TensorProduct.smul_tmul', hz] using h0
  obtain ⟨i, hi⟩ := plane_detected r
  have hh := congrArg (fun d : derivationLie ℝ 3 => d.val (e ℝ 3 i)) hx
  change action ℝ (plane r false) (e ℝ 3 i) = 0 at hh
  rw [action_e, ← Int.cast_smul_eq_zsmul ℝ] at hh
  exact (smul_ne_zero (Int.cast_ne_zero.mpr hi)
    (by rw [← basis_apply]; exact (basis ℝ 3).ne_zero _)) hh

def signedSpeed (p : Fin 6 × Bool) : ℤ :=
  (if p.2 then -1 else 1) * (speed p.1 false + 6 * speed p.1 true)

/-- Twelve nonzero tests and 144 comparisons take 37 ms. -/
theorem separates : ∀ p, signedSpeed p ≠ 0 ∧ ∀ q, signedSpeed p = signedSpeed q → p = q := by
  decide +kernel

def pairing (r s : Fin 6) : ℤ :=
  (dual r).1 * (weight s).1 + (dual r).2 * (weight s).2

/-- Six diagonal pairings take 5 ms. -/
theorem normalized : ∀ r, pairing r r = 2 := by decide +kernel

/-- The simple pair consists of row zero and the negative of row four. Two entries take 5 ms. -/
theorem simple_pair : -pairing 0 4 = -3 ∧ -pairing 4 0 = -1 := by decide +kernel

/-- For 36 ordered pairs a search over six intermediate rows takes 23 ms. -/
theorem connected : ∀ r s, ∃ t, pairing r t ≠ 0 ∧ pairing t s ≠ 0 := by decide +kernel

noncomputable def rootVector (p : Fin 6 × Bool) : ComplexLie :=
  vector p.1 (if p.2 then -Complex.I else Complex.I)

theorem rootVector_ne (p : Fin 6 × Bool) : rootVector p ≠ 0 := by
  apply vector_ne
  split <;> simp

noncomputable def regular : ComplexLie :=
  lift (H ℝ false) + (6 : ℂ) • lift (H ℝ true)

theorem regular_eigen (p : Fin 6 × Bool) :
    ⁅regular, rootVector p⁆ = (Complex.I * signedSpeed p) • rootVector p := by
  have expand (u v w : ComplexLie) :
      ⁅u + (6 : ℂ) • v, w⁆ = ⁅u, w⁆ + (6 : ℂ) • ⁅v, w⁆ := by
    exact (add_lie u ((6 : ℂ) • v) w).trans (congrArg (⁅u, w⁆ + ·) (smul_lie (6 : ℂ) v w))
  let z := if p.2 then -Complex.I else Complex.I
  have hz : z * z = -1 := by unfold z; split <;> simp
  rw [regular, rootVector, expand, eigen p.1 false hz, eigen p.1 true hz,
    smul_smul, ← add_smul]
  congr 1
  unfold signedSpeed z
  split <;> push_cast <;> ring

/-- Signed rows in the positive cone of row zero and minus row four.
Six searches over 16 pairs take 28 ms. -/
theorem positive_coordinates : ∀ r, ∃ m n : Fin 4,
    (weight r = ((m.val : ℤ) - 2 * n.val, -(n.val : ℤ)) ∨
     weight r = (2 * (n.val : ℤ) - m.val, (n.val : ℤ))) ∧ (m ≠ 0 ∨ n ≠ 0) := by
  decide +kernel

noncomputable def adRegular : Module.End ℂ ComplexLie where
  toFun v := ⁅regular, v⁆
  map_add' v w := lie_add regular v w
  map_smul' c v := lie_smul c regular v

theorem independent : LinearIndependent ℂ rootVector := by
  apply adRegular.eigenvectors_linearIndependent' (fun p => Complex.I * signedSpeed p)
  · intro p q h
    exact (separates p).2 q (Int.cast_injective (mul_left_cancel₀ Complex.I_ne_zero h))
  · intro p
    exact ⟨Module.End.mem_eigenspace_iff.mpr (regular_eigen p), rootVector_ne p⟩

noncomputable def axes (j : Fin 2) := lift (H ℝ (decide (j = 1)))

theorem axes_independent : LinearIndependent ℂ axes := by
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have a := eigen 1 true Complex.I_mul_I
    change lift (H ℝ true) = 0 at h
    rw [h, zero_lie, show speed 1 true = 1 by decide, Int.cast_one, mul_one] at a
    exact smul_ne_zero Complex.I_ne_zero (vector_ne 1 Complex.I_re) a.symm
  · intro c h
    change c • lift (H ℝ true) = lift (H ℝ false) at h
    have a := eigen 0 false Complex.I_mul_I
    have b := eigen 0 true Complex.I_mul_I
    rw [show speed 0 true = 0 by decide, Int.cast_zero, mul_zero, zero_smul] at b
    rw [← h, smul_lie c (lift (H ℝ true)) (vector 0 Complex.I), b, smul_zero,
      show speed 0 false = 1 by decide, Int.cast_one, mul_one] at a
    exact smul_ne_zero Complex.I_ne_zero (vector_ne 0 Complex.I_re) a.symm

theorem complex_dimension : Module.finrank ℂ ComplexLie = 14 := by
  unfold ComplexLie
  rw [Module.finrank_baseChange]
  exact finrank_real_octonion_derivations

theorem vectors_in_range : Submodule.span ℂ (Set.range rootVector) ≤
    LinearMap.range adRegular := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  have hn : Complex.I * (signedSpeed p : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (separates p).1)
  refine ⟨(Complex.I * signedSpeed p)⁻¹ • rootVector p, ?_⟩
  rw [map_smul, show adRegular (rootVector p) = _ from regular_eigen p, inv_smul_smul₀ hn]

theorem axes_in_kernel : Submodule.span ℂ (Set.range axes) ≤ LinearMap.ker adRegular := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change ⁅regular, axes j⁆ = 0
  have expand (u v w : ComplexLie) :
      ⁅u + (6 : ℂ) • v, w⁆ = ⁅u, w⁆ + (6 : ℂ) • ⁅v, w⁆ :=
    (add_lie u ((6 : ℂ) • v) w).trans (congrArg (⁅u, w⁆ + ·) (smul_lie (6 : ℂ) v w))
  have h : ⁅lift (H ℝ false), lift (H ℝ true)⁆ = 0 := by
    rw [lift, lift, bracket_tmul, lie_axes, TensorProduct.tmul_zero]
  have h' : ⁅lift (H ℝ true), lift (H ℝ false)⁆ = 0 :=
    by rw [← lie_skew, h, neg_zero]
  rw [regular, expand]
  fin_cases j
  · change ⁅lift (H ℝ false), lift (H ℝ false)⁆ + (6 : ℂ) • ⁅_, lift (H ℝ false)⁆ = 0
    rw [lie_self, h', smul_zero, add_zero]
  · change ⁅lift (H ℝ false), lift (H ℝ true)⁆ + (6 : ℂ) • ⁅_, lift (H ℝ true)⁆ = 0
    rw [lie_self, h, smul_zero, add_zero]

theorem centralizer : LinearMap.ker adRegular = Submodule.span ℂ (Set.range axes) := by
  have h := adRegular.finrank_range_add_finrank_ker
  rw [complex_dimension] at h
  have h₁ := Submodule.finrank_mono vectors_in_range
  have h₂ := Submodule.finrank_mono axes_in_kernel
  rw [finrank_span_eq_card independent] at h₁
  rw [finrank_span_eq_card axes_independent] at h₂
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq axes_in_kernel
  rw [finrank_span_eq_card axes_independent]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h₁ h₂ ⊢
  omega

theorem disjoint :
    Disjoint (Submodule.span ℂ (Set.range rootVector)) (Submodule.span ℂ (Set.range axes)) := by
  rw [← centralizer]
  apply Submodule.disjoint_ker_of_finrank_le
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  have hn : Complex.I * (signedSpeed p : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (separates p).1)
  refine ⟨(Complex.I * signedSpeed p)⁻¹ • rootVector p,
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩), ?_⟩
  rw [map_smul, show adRegular (rootVector p) = _ from regular_eigen p, inv_smul_smul₀ hn]

theorem exhaust :
    Submodule.span ℂ (Set.range rootVector) ⊔ Submodule.span ℂ (Set.range axes) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℂ (Set.range rootVector)) (Submodule.span ℂ (Set.range axes))
  rw [disjoint.eq_bot, finrank_bot, add_zero, finrank_span_eq_card independent,
    finrank_span_eq_card axes_independent] at h
  rw [h, complex_dimension]
  simp

end CayleyDickson.Tower.RootPlane
