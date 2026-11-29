/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Artin
public import GororobaMath.CayleyDickson.ResidueProduct
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Valuation jumps of products in the Cayley-Dickson tower

Convention: `K` is a field with the identity as star and `v : Valuation K Γ` is a
multiplicative valuation (Mathlib's `Valuation`, values in a linearly ordered commutative group
with zero). The additive valuation of the literature is `-log v`, so a lower bound on a sum of
additive valuations reads as an upper bound on a product of multiplicative ones, and the strict
jump "`Δv > 0`" reads as a strict inequality in the opposite direction. The valuation ring is
`v.integer`. The residue field enters as a commutative ring `F` with the identity as star and
a ring map `res : v.integer →+* F` whose kernel is the maximal ideal, that is
`res a = 0 ↔ v a < 1` (the hypothesis `hres`). `Tower.residueMap v`, the quotient of the
valuation ring by `Valuation.ltIdeal v 1`, discharges `hres` for every `v`.

`Tower.nrm v n x` is the largest value of `v` on the coordinates of `x : Tower K n`
(the minimum of the additive valuations), by recursion on the level. `Tower.leadResidue v res x`,
the leading residue `in x`, is the image under `Tower.map res n` of the integral element
`c⁻¹ • x`, where `c` is a fixed scalar with `v c = nrm x`.

## Main results

* `Tower.nrm_smul`: `nrm (c • x) = v c * nrm x`.
* `Tower.nrm_mul_le` and `Tower.nrm_mul_lt_iff`, at every level: for nonzero `x` and `y`,
  `nrm (x * y) ≤ nrm x * nrm y`, strict exactly when `leadResidue x * leadResidue y = 0`.
  The bound needs no residue ring.
* `Tower.residueMap_eq_zero_iff` and `Tower.nrm_mul_lt_iff_residueMap`: the hypothesis `hres`
  holds for the quotient map of every valuation, and the jump law holds with it.
  `Tower.nrm_mul_lt_iff_hahn` instantiates it at `HahnSeries ℚ ℚ` with its order valuation.
* `Tower.nrm_mul_eq_of_le_three`: at levels 0 to 3, when `F` is ordered with nonnegative
  squares and no zero divisors, `nrm (x * y) = nrm x * nrm y` for nonzero `x` and `y`.
* `Tower.nrm_associator_le` and `Tower.nrm_associator_lt_iff`, at every level:
  `nrm (associator x y z) ≤ nrm x * nrm y * nrm z`, strict exactly when the associator of the
  leading residues vanishes.
* `Tower.nrm_associator_lt_of_mem_twoGenSpan`: at levels 0 to 3 the jump is strict when the
  leading residues lie in the span of `1`, `a`, `b` and `a * b`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u v w

section Norm

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {Γ : Type v}
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- The largest value of `v` on the coordinates of an element of `Tower K n`. -/
def nrm : (n : ℕ) → Tower K n → Γ
  | 0, x => v (show K from x)
  | n + 1, x => max (nrm n (CayleyDickson.re x)) (nrm n (CayleyDickson.im x))

variable {v}

omit [StarRing K] [TrivialStar K] in
theorem nrm_mk {n : ℕ} (a b : Tower K n) : nrm v (n + 1) (mk a b) = max (nrm v n a) (nrm v n b) :=
  rfl

omit [TrivialStar K] in
theorem nrm_eq_zero_iff : ∀ (n : ℕ) (x : Tower K n), nrm v n x = 0 ↔ x = 0
  | 0, x => Valuation.zero_iff v (x := (show K from x))
  | n + 1, x => by
    obtain ⟨a, b⟩ := x
    change nrm v (n + 1) (mk a b) = 0 ↔ mk a b = 0
    rw [nrm_mk, zero_eq_mk, mk_inj, ← nrm_eq_zero_iff n a, ← nrm_eq_zero_iff n b]
    constructor
    · intro h
      exact ⟨le_antisymm (h ▸ le_max_left _ _) zero_le, le_antisymm (h ▸ le_max_right _ _)
        zero_le⟩
    · rintro ⟨ha, hb⟩
      rw [ha, hb, max_self]

omit [TrivialStar K] in
/-- Scalars of the field multiply the norm by their valuation. -/
theorem nrm_smul (c : K) : ∀ (n : ℕ) (x : Tower K n), nrm v n (c • x) = v c * nrm v n x
  | 0, x => by
    change v (c * (show K from x)) = v c * v (show K from x)
    exact _root_.map_mul v c _
  | n + 1, x => by
    obtain ⟨a, b⟩ := x
    change nrm v (n + 1) (c • mk a b) = v c * nrm v (n + 1) (mk a b)
    rw [smul_mk, nrm_mk, nrm_mk, nrm_smul c n a, nrm_smul c n b]
    exact (Monotone.map_max (f := fun t => v c * t) (fun _ _ h => mul_le_mul' le_rfl h)).symm

omit [StarRing K] [TrivialStar K] in
/-- Some coordinate attains the norm. -/
theorem exists_val_eq_nrm : ∀ (n : ℕ) (x : Tower K n), ∃ c : K, v c = nrm v n x
  | 0, x => ⟨show K from x, rfl⟩
  | n + 1, x => by
    obtain ⟨a, b⟩ := x
    change ∃ c : K, v c = nrm v (n + 1) (mk a b)
    rw [nrm_mk]
    rcases max_choice (nrm v n a) (nrm v n b) with h | h
    · rw [h]
      exact exists_val_eq_nrm n a
    · rw [h]
      exact exists_val_eq_nrm n b

/-- The ring map of the valuation ring into the field. -/
abbrev incl (v : Valuation K Γ) : v.integer →+* K := v.integer.subtype

end Norm

section Residue

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {Γ : Type v}
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {F : Type w} [CommRing F] [StarRing F] [TrivialStar F]

/-- The identity as star on the valuation ring. -/
local instance instStarRingInteger : StarRing v.integer := starRingOfComm

local instance instTrivialStarInteger : TrivialStar v.integer := ⟨fun _ => rfl⟩

omit [StarRing K] [TrivialStar K] in
/-- An integral element has norm at most one. -/
theorem nrm_map_incl_le_one : ∀ (n : ℕ) (z : Tower v.integer n), nrm v n (map (incl v) n z) ≤ 1
  | 0, z => (Valuation.mem_integer_iff v _).mp z.2
  | n + 1, z => by
    obtain ⟨a, b⟩ := z
    change nrm v (n + 1) (map (incl v) (n + 1) (mk a b)) ≤ 1
    rw [map_mk, nrm_mk]
    exact max_le (nrm_map_incl_le_one n a) (nrm_map_incl_le_one n b)

omit [StarRing K] [TrivialStar K] in
/-- An element of norm at most one comes from the valuation ring. -/
theorem exists_map_incl : ∀ (n : ℕ) (x : Tower K n), nrm v n x ≤ 1 →
    ∃ z : Tower v.integer n, map (incl v) n z = x
  | 0, x, h => ⟨⟨show K from x, (Valuation.mem_integer_iff v _).mpr h⟩, rfl⟩
  | n + 1, x, h => by
    obtain ⟨a, b⟩ := x
    change nrm v (n + 1) (mk a b) ≤ 1 at h
    rw [nrm_mk, max_le_iff] at h
    obtain ⟨a', ha⟩ := exists_map_incl n a h.1
    obtain ⟨b', hb⟩ := exists_map_incl n b h.2
    exact ⟨mk a' b', by rw [map_mk, ha, hb]; rfl⟩

variable (res : v.integer →+* F)

omit [StarRing K] [TrivialStar K] [TrivialStar F] in
/-- The kernel of `res` is the maximal ideal: the coordinatewise form is a norm below one. -/
theorem nrm_map_incl_lt_one_iff (hres : ∀ a : v.integer, res a = 0 ↔ v (a : K) < 1) :
    ∀ (n : ℕ) (z : Tower v.integer n), nrm v n (map (incl v) n z) < 1 ↔ map res n z = 0
  | 0, z => (hres z).symm
  | n + 1, z => by
    obtain ⟨a, b⟩ := z
    change nrm v (n + 1) (map (incl v) (n + 1) (mk a b)) < 1 ↔ map res (n + 1) (mk a b) = 0
    rw [map_mk, map_mk, nrm_mk, max_lt_iff, nrm_map_incl_lt_one_iff hres n a,
      nrm_map_incl_lt_one_iff hres n b, zero_eq_mk, mk_inj]

variable (v) in
/-- A scalar whose valuation is the norm of `x`. -/
noncomputable def leadScalar {n : ℕ} (x : Tower K n) : K :=
  Classical.choose (exists_val_eq_nrm (v := v) n x)

omit [StarRing K] [TrivialStar K] in
theorem val_leadScalar {n : ℕ} (x : Tower K n) : v (leadScalar v x) = nrm v n x :=
  Classical.choose_spec (exists_val_eq_nrm n x)

omit [TrivialStar K] in
theorem leadScalar_ne_zero {n : ℕ} {x : Tower K n} (hx : x ≠ 0) : leadScalar v x ≠ 0 := fun h => by
  have h0 := val_leadScalar (v := v) x
  rw [h, _root_.map_zero] at h0
  exact hx ((nrm_eq_zero_iff n x).mp h0.symm)

omit [TrivialStar K] in
/-- The normalized element `c⁻¹ • x` has norm one. -/
theorem nrm_inv_smul {n : ℕ} {x : Tower K n} (hx : x ≠ 0) :
    nrm v n ((leadScalar v x)⁻¹ • x) = 1 := by
  have hn : nrm v n x ≠ 0 := fun h => hx ((nrm_eq_zero_iff n x).mp h)
  rw [nrm_smul, map_inv₀, val_leadScalar]
  exact inv_mul_cancel₀ hn

variable (v) in
/-- The leading residue of an element: the residue of `c⁻¹ • x` for the scalar `c` of
`leadScalar`, and zero when that element is not integral. -/
noncomputable def leadResidue {n : ℕ} (x : Tower K n) : Tower F n :=
  if h : nrm v n ((leadScalar v x)⁻¹ • x) ≤ 1 then
    map res n (Classical.choose (exists_map_incl n _ h))
  else 0

omit [TrivialStar K] [TrivialStar F] in
/-- A nonzero element is a scalar multiple of an integral element whose residue is the leading
residue. -/
theorem exists_leadResidue {n : ℕ} {x : Tower K n} (hx : x ≠ 0) :
    ∃ z : Tower v.integer n, map (incl v) n z = (leadScalar v x)⁻¹ • x ∧
      leadResidue v res x = map res n z := by
  have h : nrm v n ((leadScalar v x)⁻¹ • x) ≤ 1 := (nrm_inv_smul hx).le
  refine ⟨Classical.choose (exists_map_incl n _ h), Classical.choose_spec (exists_map_incl n _ h),
    ?_⟩
  simp only [leadResidue, h, ↓reduceDIte]

omit [TrivialStar K] in
theorem eq_leadScalar_smul {n : ℕ} {x : Tower K n} (hx : x ≠ 0) {z : Tower v.integer n}
    (hz : map (incl v) n z = (leadScalar v x)⁻¹ • x) : x = leadScalar v x • map (incl v) n z := by
  rw [hz, smul_inv_smul₀ (leadScalar_ne_zero hx)]

omit [TrivialStar K] [TrivialStar F] in
theorem leadResidue_ne_zero (hres : ∀ a : v.integer, res a = 0 ↔ v (a : K) < 1) {n : ℕ}
    {x : Tower K n}
    (hx : x ≠ 0) : leadResidue v res x ≠ 0 := by
  obtain ⟨z, hz, hl⟩ := exists_leadResidue res hx
  intro h0
  rw [hl] at h0
  have h1 := (nrm_map_incl_lt_one_iff res hres n z).mpr h0
  rw [hz, nrm_inv_smul hx] at h1
  exact lt_irrefl _ h1

omit [TrivialStar K] in
theorem nrm_ne_zero {n : ℕ} {x : Tower K n} (hx : x ≠ 0) : nrm v n x ≠ 0 :=
  fun h => hx ((nrm_eq_zero_iff n x).mp h)

/-- Multiplying by an element of norm at most one gives `a * t < a` exactly when `t < 1`. -/
theorem mul_lt_self_iff_lt_one {a t : Γ} (ha : a ≠ 0) : a * t < a ↔ t < 1 := by
  have ha' : 0 < a := zero_lt_iff.mpr ha
  have := mul_lt_mul_iff_right₀ (b := t) (c := 1) ha'
  rwa [mul_one] at this

theorem smul_mul_smul_integral {n : ℕ} (c d : K) (z w : Tower v.integer n) :
    (c • map (incl v) n z) * (d • map (incl v) n w) = (c * d) • map (incl v) n (z * w) := by
  rw [smul_mul_smul, Tower.map_mul (incl v) n]

theorem associator_smul_smul_smul {n : ℕ} (r s t : K) (x y z : Tower K n) :
    associator (r • x) (s • y) (t • z) = (r * s * t) • associator x y z := by
  unfold associator
  rw [smul_mul_smul, smul_mul_smul, smul_mul_smul, smul_mul_smul, mul_assoc r s t, smul_sub]

omit [TrivialStar K] in
/-- A nonzero element is a scalar multiple of an integral element. -/
theorem exists_integral_lead {n : ℕ} {x : Tower K n} (hx : x ≠ 0) :
    ∃ z : Tower v.integer n, map (incl v) n z = (leadScalar v x)⁻¹ • x :=
  exists_map_incl n _ (nrm_inv_smul hx).le

/-- The decomposition of the product of two nonzero elements, without a residue ring. -/
theorem mul_decomp_int {n : ℕ} {x y : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z w : Tower v.integer n,
      x * y = (leadScalar v x * leadScalar v y) • map (incl v) n (z * w) := by
  obtain ⟨z, hz⟩ := exists_integral_lead (v := v) hx
  obtain ⟨w, hw⟩ := exists_integral_lead (v := v) hy
  refine ⟨z, w, ?_⟩
  calc x * y = (leadScalar v x • map (incl v) n z) * (leadScalar v y • map (incl v) n w) :=
        congrArg₂ (· * ·) (eq_leadScalar_smul hx hz) (eq_leadScalar_smul hy hw)
    _ = _ := smul_mul_smul_integral _ _ z w

/-- The decomposition of the associator of three nonzero elements, without a residue ring. -/
theorem associator_decomp_int {n : ℕ} {x y t : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) :
    ∃ z w u : Tower v.integer n, associator x y t =
      (leadScalar v x * leadScalar v y * leadScalar v t) •
        map (incl v) n (associator z w u) := by
  obtain ⟨z, hz⟩ := exists_integral_lead (v := v) hx
  obtain ⟨w, hw⟩ := exists_integral_lead (v := v) hy
  obtain ⟨u, hu⟩ := exists_integral_lead (v := v) ht
  refine ⟨z, w, u, ?_⟩
  calc associator x y t = associator (leadScalar v x • map (incl v) n z)
        (leadScalar v y • map (incl v) n w) (leadScalar v t • map (incl v) n u) := by
        rw [← eq_leadScalar_smul hx hz, ← eq_leadScalar_smul hy hw, ← eq_leadScalar_smul ht hu]
    _ = _ := by rw [associator_smul_smul_smul, map_associator]

omit [TrivialStar F] in
/-- The leading data of two nonzero elements: integral lifts with their scalars, and the
decomposition of the product. -/
theorem mul_decomp {n : ℕ} {x y : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z w : Tower v.integer n, leadResidue v res x = map res n z ∧
      leadResidue v res y = map res n w ∧
      x * y = (leadScalar v x * leadScalar v y) • map (incl v) n (z * w) := by
  obtain ⟨z, hz, hlz⟩ := exists_leadResidue res hx
  obtain ⟨w, hw, hlw⟩ := exists_leadResidue res hy
  refine ⟨z, w, hlz, hlw, ?_⟩
  calc x * y = (leadScalar v x • map (incl v) n z) * (leadScalar v y • map (incl v) n w) :=
        congrArg₂ (· * ·) (eq_leadScalar_smul hx hz) (eq_leadScalar_smul hy hw)
    _ = _ := smul_mul_smul_integral _ _ z w

/-- The jump law of a product at every level: the norm of a product is at most the product of
the norms. -/
theorem nrm_mul_le {n : ℕ} {x y : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm v n (x * y) ≤ nrm v n x * nrm v n y := by
  obtain ⟨z, w, h⟩ := mul_decomp_int (v := v) hx hy
  rw [h, nrm_smul, _root_.map_mul, val_leadScalar, val_leadScalar]
  exact mul_le_of_le_one_right' (nrm_map_incl_le_one n _)

/-- The jump of a product is strict exactly when the leading residues multiply to zero. -/
theorem nrm_mul_lt_iff (hres : ∀ a : v.integer, res a = 0 ↔ v (a : K) < 1) {n : ℕ}
    {x y : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm v n (x * y) < nrm v n x * nrm v n y ↔ leadResidue v res x * leadResidue v res y = 0 := by
  obtain ⟨z, w, hz, hw, h⟩ := mul_decomp res hx hy
  rw [h, nrm_smul, _root_.map_mul, val_leadScalar, val_leadScalar,
    mul_lt_self_iff_lt_one (mul_ne_zero (nrm_ne_zero hx) (nrm_ne_zero hy)),
    nrm_map_incl_lt_one_iff res hres n, hz, hw, ← map_mul]

/-- At levels 0 to 3 the norm is multiplicative over a residue ring that is ordered with
nonnegative squares and has no zero divisors. -/
theorem nrm_mul_eq_of_le_three [PartialOrder F] [IsOrderedAddMonoid F] [NoZeroDivisors F]
    (hsq : ∀ s : F, 0 ≤ s * s) (hres : ∀ a : v.integer, res a = 0 ↔ v (a : K) < 1) {n : ℕ}
    (hn : n ≤ 3) {x y : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm v n (x * y) = nrm v n x * nrm v n y := by
  refine le_antisymm (nrm_mul_le hx hy) (not_lt.mp fun h => ?_)
  rcases mul_eq_zero_of_le_three hsq hn ((nrm_mul_lt_iff res hres hx hy).mp h) with h0 | h0
  · exact leadResidue_ne_zero res hres hx h0
  · exact leadResidue_ne_zero res hres hy h0

omit [TrivialStar F] in
/-- The decomposition of an associator of three nonzero elements. -/
theorem associator_decomp {n : ℕ} {x y t : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) :
    ∃ z w u : Tower v.integer n, leadResidue v res x = map res n z ∧
      leadResidue v res y = map res n w ∧
      leadResidue v res t = map res n u ∧ associator x y t =
        (leadScalar v x * leadScalar v y * leadScalar v t) • map (incl v) n (associator z w u) := by
  obtain ⟨z, hz, hlz⟩ := exists_leadResidue res hx
  obtain ⟨w, hw, hlw⟩ := exists_leadResidue res hy
  obtain ⟨u, hu, hlu⟩ := exists_leadResidue res ht
  refine ⟨z, w, u, hlz, hlw, hlu, ?_⟩
  have hx' := eq_leadScalar_smul hx hz
  have hy' := eq_leadScalar_smul hy hw
  have ht' := eq_leadScalar_smul ht hu
  calc associator x y t = associator (leadScalar v x • map (incl v) n z)
        (leadScalar v y • map (incl v) n w) (leadScalar v t • map (incl v) n u) := by
        rw [← hx', ← hy', ← ht']
    _ = _ := by rw [associator_smul_smul_smul, map_associator]

/-- The jump law of an associator at every level. -/
theorem nrm_associator_le {n : ℕ} {x y t : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) :
    nrm v n (associator x y t) ≤ nrm v n x * nrm v n y * nrm v n t := by
  obtain ⟨z, w, u, h⟩ := associator_decomp_int (v := v) hx hy ht
  rw [h, nrm_smul, _root_.map_mul, _root_.map_mul, val_leadScalar, val_leadScalar, val_leadScalar]
  exact mul_le_of_le_one_right' (nrm_map_incl_le_one n _)

/-- The jump of an associator is strict exactly when the associator of the leading residues
vanishes. -/
theorem nrm_associator_lt_iff (hres : ∀ a : v.integer, res a = 0 ↔ v (a : K) < 1) {n : ℕ}
    {x y t : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) :
    nrm v n (associator x y t) < nrm v n x * nrm v n y * nrm v n t ↔
      associator (leadResidue v res x) (leadResidue v res y) (leadResidue v res t) = 0 := by
  obtain ⟨z, w, u, hz, hw, hu, h⟩ := associator_decomp res hx hy ht
  rw [h, nrm_smul, _root_.map_mul, _root_.map_mul, val_leadScalar, val_leadScalar, val_leadScalar,
    mul_lt_self_iff_lt_one (mul_ne_zero (mul_ne_zero (nrm_ne_zero hx) (nrm_ne_zero hy))
      (nrm_ne_zero ht)),
    nrm_map_incl_lt_one_iff res hres n, hz, hw, hu, map_associator]

/-- At levels 0 to 3 the jump of an associator is strict when the leading residues lie in the
span of `1`, `a`, `b` and `a * b`. -/
theorem nrm_associator_lt_of_mem_twoGenSpan
    (hres : ∀ a : v.integer, res a = 0 ↔ v (a : K) < 1) {n : ℕ} (hn : n ≤ 3) (a b : Tower F n)
    {x y t : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0)
    (hxa : leadResidue v res x ∈ twoGenSpan a b) (hya : leadResidue v res y ∈ twoGenSpan a b)
    (hta : leadResidue v res t ∈ twoGenSpan a b) :
    nrm v n (associator x y t) < nrm v n x * nrm v n y * nrm v n t :=
  (nrm_associator_lt_iff res hres hx hy ht).mpr
    (associator_eq_zero_of_mem_twoGenSpan hn a b hxa hya hta)

end Residue

section Canonical

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {Γ : Type v}
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

local instance instStarRingQuotient {R : Type*} [CommRing R] (I : Ideal R) : StarRing (R ⧸ I) :=
  starRingOfComm

local instance instTrivialStarQuotient {R : Type*} [CommRing R] (I : Ideal R) :
    TrivialStar (R ⧸ I) :=
  ⟨fun _ => rfl⟩

/-- The quotient of the valuation ring by the ideal of elements of value below one. -/
abbrev residueMap : v.integer →+* v.integer ⧸ Valuation.ltIdeal v 1 :=
  Ideal.Quotient.mk (Valuation.ltIdeal v 1)

omit [StarRing K] [TrivialStar K] in
/-- The kernel of `residueMap` is the maximal ideal, for every valuation. -/
theorem residueMap_eq_zero_iff (a : v.integer) : residueMap v a = 0 ↔ v (a : K) < 1 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Valuation.mem_ltIdeal_iff]
  simp

variable {v}

/-- The jump law of a product with the canonical residue ring. -/
theorem nrm_mul_lt_iff_residueMap {n : ℕ} {x y : Tower K n} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm v n (x * y) < nrm v n x * nrm v n y ↔
      leadResidue v (residueMap v) x * leadResidue v (residueMap v) y = 0 :=
  nrm_mul_lt_iff (residueMap v) (residueMap_eq_zero_iff v) hx hy

noncomputable local instance instStarRingHahn : StarRing (HahnSeries ℚ ℚ) := starRingOfComm

local instance instTrivialStarHahn : TrivialStar (HahnSeries ℚ ℚ) := ⟨fun _ => rfl⟩

/-- The jump law of a product over Mathlib's `HahnSeries ℚ ℚ` with its order valuation. -/
theorem nrm_mul_lt_iff_hahn {n : ℕ} {x y : Tower (HahnSeries ℚ ℚ) n} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm (HahnSeries.addVal ℚ ℚ) n (x * y) <
        nrm (HahnSeries.addVal ℚ ℚ) n x * nrm (HahnSeries.addVal ℚ ℚ) n y ↔
      leadResidue (HahnSeries.addVal ℚ ℚ) (residueMap (HahnSeries.addVal ℚ ℚ)) x *
        leadResidue (HahnSeries.addVal ℚ ℚ) (residueMap (HahnSeries.addVal ℚ ℚ)) y = 0 :=
  nrm_mul_lt_iff_residueMap hx hy

end Canonical

end Tower

end CayleyDickson
