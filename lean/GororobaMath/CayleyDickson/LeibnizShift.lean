/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.BasisExt
public import GororobaMath.CayleyDickson.CzMatrix
public import GororobaMath.CayleyDickson.Derivation
public import GororobaMath.CayleyDickson.LeftMulMatrix

/-!
# Derivation equations by XOR shift

For the signed basis product of `Tower K k`, write the column of `D` at `i`
as coordinates indexed by `i ^^^ p`. In the Leibniz equation at `i,j`, the
coordinate `i ^^^ j ^^^ p` uses only entries of shift `p`. The three signs
come from the input product and the two products after applying `D`.

The coefficient equations and both inverse laws use a commutative ring.
In `rocq/quantum/CdTowerShiftEquation.v`, `leibniz_iff` and `assemble_leibniz_iff`
read `leibniz_iff_shift` and `assembleShifts_leibniz_iff` with identity star.
`entry_assemble` reads `shiftEntry_assembleShifts` on bounded natural indices.
`assemble_entry` evaluates `assembleShifts_shiftEntry` at each input.
-/

@[expose] public section

namespace CayleyDickson.Tower

section Coefficients

variable {K : Type*} [CommRing K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- The entry at row `i ^^^ p` and column `i`. -/
noncomputable def shiftEntry (D : Tower K k →ₗ[K] Tower K k) (p i : BitVec k) : K :=
  (basis K k).repr (D (e K k i)) (i ^^^ p)

/-- Each equation relates three entries from a single shift. -/
def ShiftLeibniz (p : BitVec k) (d : BitVec k → K) : Prop :=
  ∀ i j, (sign k i j : K) * d (i ^^^ j) =
    (sign k (i ^^^ p) j : K) * d i + (sign k i (j ^^^ p) : K) * d j

private theorem shiftEquation (D : Tower K k →ₗ[K] Tower K k) (p i j : BitVec k) :
    (basis K k).repr (D (e K k i * e K k j)) (i ^^^ j ^^^ p) =
      (basis K k).repr (D (e K k i) * e K k j + e K k i * D (e K k j)) (i ^^^ j ^^^ p) ↔
    (sign k i j : K) * shiftEntry D p (i ^^^ j) =
      (sign k (i ^^^ p) j : K) * shiftEntry D p i +
      (sign k i (j ^^^ p) : K) * shiftEntry D p j := by
  have hr : i ^^^ j ^^^ p ^^^ j = i ^^^ p := by
    rw [BitVec.xor_assoc i j p, BitVec.xor_assoc i, BitVec.xor_comm j p,
      BitVec.xor_assoc p j j, BitVec.xor_self, BitVec.xor_zero]
  have hl : i ^^^ (i ^^^ j ^^^ p) = j ^^^ p := by
    rw [BitVec.xor_assoc, xor_xor_cancel_left]
  rw [e_mul_e_sign, map_zsmul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul,
    map_add, Finsupp.add_apply, repr_mul_e, repr_e_mul, hr, hl]
  simp only [shiftEntry, sign]
  split_ifs <;> simp

/-- Checking the scalar systems for every shift is equivalent to the full Leibniz rule. -/
theorem leibniz_iff_shift (D : Tower K k →ₗ[K] Tower K k) :
    (∀ x y, D (x * y) = D x * y + x * D y) ↔ ∀ p, ShiftLeibniz p (shiftEntry D p) := by
  constructor
  · intro h p i j
    exact (shiftEquation D p i j).mp (by rw [h])
  · intro h
    apply leibniz_of_leibniz_e
    intro i j
    apply (basis K k).repr.injective
    ext w
    have hw := (shiftEquation D (i ^^^ j ^^^ w) i j).mpr (h _ i j)
    simpa only [xor_xor_cancel_left] using hw

/-- The rows for a fixed shift form a linear system over the coefficient ring. -/
def shiftSpace (K : Type*) [CommRing K] (p : BitVec k) : Submodule K (BitVec k → K) where
  carrier := {d | ShiftLeibniz p d}
  zero_mem' := by
    intro i j
    simp
  add_mem' := by
    intro d f hd hf i j
    simp only [Pi.add_apply, mul_add, hd i j, hf i j]
    ring
  smul_mem' := by
    intro r d hd i j
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, hd i j, mul_add]

/-- Reindex the entries of each column by the output row. -/
noncomputable def assembleShifts (d : BitVec k → BitVec k → K) :
    Tower K k →ₗ[K] Tower K k :=
  (basis K k).constr K fun i => (basis K k).equivFun.symm fun w => d (i ^^^ w) i

omit [TrivialStar K] in
theorem shiftEntry_assembleShifts (d : BitVec k → BitVec k → K) (p i : BitVec k) :
    shiftEntry (assembleShifts d) p i = d p i := by
  rw [shiftEntry, assembleShifts, ← basis_apply K k i, Module.Basis.constr_basis,
    ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, xor_xor_cancel_left]

omit [TrivialStar K] in
theorem assembleShifts_shiftEntry (D : Tower K k →ₗ[K] Tower K k) :
    assembleShifts (shiftEntry D) = D := by
  apply (basis K k).ext
  intro i
  apply (basis K k).equivFun.injective
  funext w
  rw [assembleShifts, Module.Basis.constr_basis, LinearEquiv.apply_symm_apply,
    shiftEntry, xor_xor_cancel_left, Module.Basis.equivFun_apply, basis_apply]

theorem assembleShifts_leibniz_iff (d : BitVec k → BitVec k → K) :
    (∀ x y, assembleShifts d (x * y) =
      assembleShifts d x * y + x * assembleShifts d y) ↔ ∀ p, ShiftLeibniz p (d p) := by
  rw [leibniz_iff_shift, show shiftEntry (assembleShifts d) = d from
    funext fun p => funext (shiftEntry_assembleShifts d p)]

omit [StarRing K] [TrivialStar K] in
theorem ShiftLeibniz.unit_entry {p : BitVec k} {d : BitVec k → K}
    (h : ShiftLeibniz p d) : d 0#k = 0 := by
  have e := h 0#k 0#k
  simp only [BitVec.zero_xor, sign, negSign_zero_left, negSign_zero_right, Bool.false_eq_true,
    ↓reduceIte, Int.cast_one, one_mul] at e
  exact add_left_cancel (show d 0 + d 0 = d 0 + 0 by rw [add_zero]; exact e.symm)

omit [StarRing K] [TrivialStar K] in
theorem ShiftLeibniz.propagate {p : BitVec k} {d : BitVec k → K}
    (h : ShiftLeibniz p d) {i j : BitVec k} (hi : d i = 0) (hj : d j = 0) :
    d (i ^^^ j) = 0 := by
  have e := h i j
  rw [hi, hj, mul_zero, mul_zero, add_zero] at e
  unfold sign at e
  split_ifs at e <;> simpa using e

omit [StarRing K] [TrivialStar K] in
theorem ShiftLeibniz.scalar_entry {p : BitVec k} {d : BitVec k → K}
    (h : ShiftLeibniz p d) (h2 : Function.Injective ((2 : K) * ·)) : d p = 0 := by
  have e := h p p
  rw [BitVec.xor_self, h.unit_entry, mul_zero] at e
  unfold sign at e
  rw [negSign_zero_left, negSign_zero_right] at e
  apply h2
  simpa [two_mul] using e.symm

omit [StarRing K] [TrivialStar K] in
theorem ShiftLeibniz.diagonal_entry {d : BitVec k → K} (h : ShiftLeibniz 0#k d)
    (h2 : Function.Injective ((2 : K) * ·)) (i : BitVec k) : d i = 0 := by
  have e := h i i
  rw [BitVec.xor_self, h.unit_entry, mul_zero, BitVec.xor_zero, ← two_mul] at e
  have hz : (sign k i i : K) * d i = 0 := h2 (by simpa using e.symm)
  unfold sign at hz
  split_ifs at hz <;> simpa using hz

end Coefficients

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

theorem mem_leibnizSubmodule_iff_shift (D : Tower K k →ₗ[K] Tower K k) :
    D ∈ leibnizSubmodule K k ↔ ∀ p, ShiftLeibniz p (shiftEntry D p) :=
  leibniz_iff_shift D

omit [StarRing K] [TrivialStar K] in
/-- In shift zero the equation at the unit kills the first entry and
the equation at each equal pair kills twice the diagonal entry. -/
theorem ShiftLeibniz.zero_shift [NeZero (2 : K)] {d : BitVec k → K}
    (h : ShiftLeibniz 0#k d) : d = 0 := by
  funext i
  exact h.diagonal_entry (mul_right_injective₀ (NeZero.ne 2)) i

/-- The shifts are independent parameters. Every family of solutions reconstructs
a unique derivation, and every derivation supplies such a family. -/
noncomputable def leibnizEquivShifts (K : Type*) [Field K] [StarRing K] [TrivialStar K] (k : ℕ) :
    leibnizSubmodule K k ≃ₗ[K] ((p : BitVec k) → shiftSpace K p) where
  toFun D p := ⟨shiftEntry D.val p, (mem_leibnizSubmodule_iff_shift D.val).mp D.property p⟩
  invFun d := ⟨assembleShifts (fun p => (d p).val),
    (assembleShifts_leibniz_iff _).2 fun p => (d p).property⟩
  left_inv D := Subtype.ext (assembleShifts_shiftEntry D.val)
  right_inv d := by
    funext p
    apply Subtype.ext
    funext i
    exact shiftEntry_assembleShifts (fun q => (d q).val) p i
  map_add' D E := by
    funext p
    apply Subtype.ext
    funext i
    change shiftEntry (D.val + E.val) p i = shiftEntry D.val p i + shiftEntry E.val p i
    simp [shiftEntry]
  map_smul' r D := by
    funext p
    apply Subtype.ext
    funext i
    change shiftEntry (r • D.val) p i = r • shiftEntry D.val p i
    simp [shiftEntry]

/-- The dimension problem separates into one nullity for each XOR shift. -/
theorem finrank_leibniz_eq_sum_shifts (K : Type*) [Field K] [StarRing K] [TrivialStar K] (k : ℕ) :
    Module.finrank K (leibnizSubmodule K k) =
      ∑ p : BitVec k, Module.finrank K (shiftSpace K p) := by
  rw [(leibnizEquivShifts K k).finrank_eq, Module.finrank_pi_fintype]

namespace OctonionShift

private abbrev I := BitVec 3

private def first (p : I) : I := if p = 1 then 2 else 1

private def second (p : I) : I := if p.toNat < 4 then 4 else 2

/-- Seven nonzero shifts cover eight indices each. Lean 4.35 takes 18 ms with async off. -/
private theorem cover : ∀ p : I, p ≠ 0 → ∀ i : I,
    i = 0 ∨ i = p ∨ i = first p ∨ i = second p ∨ i = first p ^^^ second p ∨
    i = p ^^^ first p ∨ i = p ^^^ second p ∨ i = p ^^^ (first p ^^^ second p) := by
  decide +kernel

/-- Opposite signed rotations on two pairs of imaginary units. -/
private def rotation (p a b i : I) : ℤ :=
  if i = a ∨ i = p ^^^ a then sign 3 p i
  else if i = a ^^^ b ∨ i = p ^^^ (a ^^^ b) then -sign 3 p i else 0

private def axes (p : I) (t : Bool) : I := if t then second p else first p

private def column (p : I) (t : Bool) : I → ℤ := rotation p (axes p t) (axes p (!t))

/-- Two readings per nonzero shift give 14 cases. Lean 4.35 takes 16 ms with async off. -/
private theorem readings : ∀ p : I, p ≠ 0 → ∀ t : Bool,
    sign 3 p (axes p t) * column p t (axes p t) = 1 ∧
    column p t (axes p (!t)) = 0 := by
  decide +kernel

/-- Seven shifts, two rotations and 64 products give 896 equations. Lean 4.35 takes
416 ms with asynchronous elaboration off. -/
private theorem rotation_rule : ∀ p : I, p ≠ 0 → ∀ (t : Bool) (i j : I),
    sign 3 i j * column p t (i ^^^ j) =
      sign 3 (i ^^^ p) j * column p t i + sign 3 i (j ^^^ p) * column p t j := by
  decide +kernel

variable [NeZero (2 : K)]

omit [StarRing K] [TrivialStar K] in
private theorem determined {p : I} (hp : p ≠ 0) (d : shiftSpace K p)
    (ha : d.val (first p) = 0) (hb : d.val (second p) = 0) : d = 0 := by
  have h := d.property
  change ShiftLeibniz p d.val at h
  have hz := h.unit_entry
  have hpz := h.scalar_entry (mul_right_injective₀ (NeZero.ne 2))
  have hab := h.propagate ha hb
  apply Subtype.ext
  funext i
  rcases cover p hp i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hz
  · exact hpz
  · exact ha
  · exact hb
  · exact hab
  · exact h.propagate hpz ha
  · exact h.propagate hpz hb
  · exact h.propagate hpz hab

private def readAxes (p : I) : shiftSpace K p →ₗ[K] K × K where
  toFun d := (d.val (first p), d.val (second p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def normalized (K : Type*) [Field K] (p : I) (hp : p ≠ 0) (t : Bool) :
    shiftSpace K p :=
  (sign 3 p (axes p t) : K) • (⟨fun i => (column p t i : K), by
    intro i j
    simpa only [Int.cast_add, Int.cast_mul] using
      congrArg (Int.cast (R := K)) (rotation_rule p hp t i j)⟩ : shiftSpace K p)

/-- The two free readings identify a nonzero octonion shift with a plane. -/
theorem finrank_nonzero (K : Type*) [Field K] [NeZero (2 : K)] (p : BitVec 3) (hp : p ≠ 0) :
    Module.finrank K (shiftSpace K p) = 2 := by
  have inj : Function.Injective (readAxes (K := K) p) := by
    apply (injective_iff_map_eq_zero _).2
    intro d hd
    exact determined hp d (congrArg Prod.fst hd) (congrArg Prod.snd hd)
  have surj : Function.Surjective (readAxes (K := K) p) := by
    rintro ⟨x, y⟩
    have h0 : readAxes p (normalized K p hp false) = (1, 0) := by
      apply Prod.ext
      · change (sign 3 p (axes p false) : K) * (column p false (axes p false) : K) = 1
        rw [← Int.cast_mul, (readings p hp false).1, Int.cast_one]
      · change (sign 3 p (axes p false) : K) * (column p false (axes p (!false)) : K) = 0
        rw [(readings p hp false).2, Int.cast_zero, mul_zero]
    have h1 : readAxes p (normalized K p hp true) = (0, 1) := by
      apply Prod.ext
      · change (sign 3 p (axes p true) : K) * (column p true (axes p (!true)) : K) = 0
        rw [(readings p hp true).2, Int.cast_zero, mul_zero]
      · change (sign 3 p (axes p true) : K) * (column p true (axes p true) : K) = 1
        rw [← Int.cast_mul, (readings p hp true).1, Int.cast_one]
    refine ⟨x • normalized K p hp false + y • normalized K p hp true, ?_⟩
    rw [map_add, map_smul, map_smul, h0, h1]
    simp
  rw [(LinearEquiv.ofBijective _ ⟨inj, surj⟩).finrank_eq, Module.finrank_prod]
  simp

end OctonionShift

/-- The seven nonzero octonion shifts each supply two free coefficients. -/
theorem finrank_octonion_derivations (K : Type*) [Field K] [StarRing K] [TrivialStar K]
    [NeZero (2 : K)] : Module.finrank K (leibnizSubmodule K 3) = 14 := by
  rw [finrank_leibniz_eq_sum_shifts]
  have dim (p : BitVec 3) : Module.finrank K (shiftSpace K p) = if p = 0 then 0 else 2 := by
    split
    · subst p
      have : Subsingleton (shiftSpace K (0 : BitVec 3)) :=
        ⟨fun d f => Subtype.ext ((ShiftLeibniz.zero_shift d.property).trans
          (ShiftLeibniz.zero_shift f.property).symm)⟩
      exact Module.finrank_zero_of_subsingleton
    · exact OctonionShift.finrank_nonzero K p ‹_›
  simp_rw [dim]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
  decide


/-- The dimension clause of Schafer (1954), Theorem 4, at the real octonion level. -/
theorem finrank_real_octonion_derivations :
    Module.finrank ℝ (leibnizSubmodule ℝ 3) = 14 :=
  finrank_octonion_derivations ℝ

theorem derivation_one (D : leibnizSubmodule K k) : D.val 1 = 0 := by
  have h := D.property 1 1
  rw [one_mul, mul_one, one_mul] at h
  exact add_left_cancel (show D.val 1 + D.val 1 = D.val 1 + 0 by rw [add_zero]; exact h.symm)

/-- A derivation kills the unit. Evaluating the shift equation at equal indices
then kills the scalar component of every basis image. -/
theorem re_derivation_eq_zero [NeZero (2 : K)] (D : leibnizSubmodule K k) (x : Tower K k) :
    re k (D.val x) = 0 := by
  have he (i : BitVec k) : (basis K k).repr (D.val (e K k i)) 0#k = 0 := by
    have h := (mem_leibnizSubmodule_iff_shift D.val).mp D.property i i i
    simp only [shiftEntry, BitVec.xor_self, e_zero, derivation_one, map_zero, Finsupp.zero_apply,
      mul_zero, sign, negSign_zero_left, negSign_zero_right, Bool.false_eq_true,
      ↓reduceIte, Int.cast_one, one_mul] at h
    rw [← two_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (NeZero.ne 2)
  rw [← dot_one_right, ← e_zero (R := K) k, dot_e_right, ← (basis K k).sum_repr x]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    basis_apply, he, smul_zero, Finset.sum_const_zero]

/-- Schafer's star compatibility for the standard tower at every level. -/
theorem derivation_star [NeZero (2 : K)] (D : leibnizSubmodule K k) (x : Tower K k) :
    D.val (star x) = star (D.val x) := by
  rw [star_eq_smul_one_sub, star_eq_smul_one_sub, map_sub, map_smul, derivation_one,
    re_derivation_eq_zero, mul_zero, zero_smul, smul_zero]

/-- Componentwise extension satisfies Leibniz without an extra star hypothesis. -/
theorem double_derivation [NeZero (2 : K)] (D : leibnizSubmodule K k)
    (x y : CayleyDickson (Tower K k)) :
    mapAdd D.val.toAddMonoidHom (x * y) =
      mapAdd D.val.toAddMonoidHom x * y + x * mapAdd D.val.toAddMonoidHom y :=
  mapAdd_leibniz D.val.toAddMonoidHom D.property (derivation_star D) x y

variable [NeZero (2 : K)]

/-- Componentwise extension embeds the derivations of each level into the next. -/
def extendDerivation (K : Type*) [Field K] [StarRing K] [TrivialStar K] [NeZero (2 : K)]
    (k : ℕ) : leibnizSubmodule K k →ₗ[K] leibnizSubmodule K (k + 1) where
  toFun D := ⟨{
    toFun := mapAdd D.val.toAddMonoidHom
    map_add' := map_add _
    map_smul' := CayleyDickson.map_smul D.val
  }, double_derivation D⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extendDerivation_injective :
    Function.Injective (extendDerivation K k) := by
  intro D E h
  apply Subtype.ext
  ext x
  exact congrArg (fun d : leibnizSubmodule K (k + 1) =>
    (show CayleyDickson (Tower K k) from d.val (mk x 0)).re) h

/-- Every level from the octonions onward has at least fourteen derivations
independent over the scalar field. -/
theorem fourteen_le_finrank_derivations (K : Type*) [Field K] [StarRing K] [TrivialStar K]
    [NeZero (2 : K)] (n : ℕ) :
    14 ≤ Module.finrank K (leibnizSubmodule K (3 + n)) := by
  induction n with
  | zero => exact (finrank_octonion_derivations K).ge
  | succ n ih =>
    exact ih.trans (LinearMap.finrank_le_finrank_of_injective (extendDerivation_injective
      (K := K) (k := 3 + n)))

end CayleyDickson.Tower
