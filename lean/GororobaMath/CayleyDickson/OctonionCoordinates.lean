/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.QuaternionClassification
public import GororobaMath.CayleyDickson.ZeroDivisorAxis
public import GororobaMath.CayleyDickson.AnnihilatorBound

/-!
# Octonion coordinates of the real tower

Level 3 + n splits into 2ⁿ octonion coordinates by its last n doublings,
under the product `mk a b * mk c d = mk (a * c - star d * b) (d * a + b * star c)`
(`Tower.mk_mul_mk`). The scalar copy `up` places a coefficient of level n in
the real part of each coordinate, and `tens z c` places the multiples `c` of
one octonion `z`, conjugating the upper half of `c` at each doubling
(`tens_mk`). For pure `z` the second is the product of `iota z` with `up c`.
Products of two such pure pieces with anticommuting octonions follow one
coefficient rule `coeffMul`, the same for every pair.
-/

@[expose] public section
noncomputable section
namespace CayleyDickson.Tower.Coordinates

abbrev O := Tower ℝ 3

/-- The level of a tower with `n` doublings above the octonions. -/
abbrev Lvl (n : ℕ) := Tower ℝ (2 + n + 1)


/-! ## Block subspaces -/

/-- Elements whose octonion coordinates all lie in `S`. -/
def blocks (S : Submodule ℝ O) : (n : ℕ) → Submodule ℝ (Lvl n)
  | 0 => S
  | n + 1 => (blocks S n).comap (reHalf ℝ (2 + n + 1)) ⊓ (blocks S n).comap (imHalf ℝ (2 + n + 1))

theorem mem_blocks_succ {S : Submodule ℝ O} {n : ℕ} {x y : Lvl n} :
    (mk x y : Lvl (n + 1)) ∈ blocks S (n + 1) ↔ x ∈ blocks S n ∧ y ∈ blocks S n := Iff.rfl

theorem blocks_mono {S T : Submodule ℝ O} (h : S ≤ T) : ∀ n, blocks S n ≤ blocks T n
  | 0 => h
  | n + 1 => by
    rintro ⟨x, y⟩ hz
    exact ⟨blocks_mono h n hz.1, blocks_mono h n hz.2⟩

theorem blocks_inf (S T : Submodule ℝ O) : ∀ n, blocks (S ⊓ T) n = blocks S n ⊓ blocks T n
  | 0 => rfl
  | n + 1 => by
    ext ⟨x, y⟩
    change (x ∈ blocks (S ⊓ T) n ∧ y ∈ blocks (S ⊓ T) n) ↔
      (x ∈ blocks S n ∧ y ∈ blocks S n) ∧ (x ∈ blocks T n ∧ y ∈ blocks T n)
    rw [blocks_inf S T n, Submodule.mem_inf, Submodule.mem_inf]
    tauto

theorem blocks_sup (S T : Submodule ℝ O) : ∀ n, blocks (S ⊔ T) n = blocks S n ⊔ blocks T n
  | 0 => rfl
  | n + 1 => by
    apply le_antisymm
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      change x ∈ blocks (S ⊔ T) n at hx
      change y ∈ blocks (S ⊔ T) n at hy
      rw [blocks_sup S T n, Submodule.mem_sup] at hx hy
      obtain ⟨x₁, h₁, x₂, h₂, rfl⟩ := hx
      obtain ⟨y₁, k₁, y₂, k₂, rfl⟩ := hy
      exact Submodule.mem_sup.mpr ⟨mk x₁ y₁, ⟨h₁, k₁⟩, mk x₂ y₂, ⟨h₂, k₂⟩, rfl⟩
    · exact sup_le (blocks_mono le_sup_left _) (blocks_mono le_sup_right _)

theorem finrank_blocks (S : Submodule ℝ O) :
    ∀ n, Module.finrank ℝ (blocks S n) = 2 ^ n * Module.finrank ℝ S
  | 0 => by rw [pow_zero, one_mul]; rfl
  | n + 1 => by
    have e := (QuaternionPair.splitEquiv (k := 2 + n + 1) (blocks S n) (blocks S n)
      (blocks S (n + 1)) (fun _ _ => Iff.rfl)).finrank_eq
    rw [Module.finrank_prod, finrank_blocks S n] at e
    exact e.symm.trans (by ring)

/-! ## The bottom octonions -/

/-- The octonions in the first coordinate. -/
def iota : (n : ℕ) → O → Lvl n
  | 0, z => z
  | n + 1, z => mk (iota n z) 0

theorem iota_add (z w : O) : ∀ n, iota n (z + w) = iota n z + iota n w
  | 0 => rfl
  | n + 1 => by
    change mk (iota n (z + w)) 0 = mk (iota n z) 0 + mk (iota n w) 0
    rw [iota_add z w n, add_mk, add_zero]

theorem iota_smul (r : ℝ) (z : O) : ∀ n, iota n (r • z) = r • iota n z
  | 0 => rfl
  | n + 1 => by
    change mk (iota n (r • z)) 0 = r • mk (iota n z) 0
    rw [iota_smul r z n, smul_mk, smul_zero]

def iotaL (n : ℕ) : O →ₗ[ℝ] Lvl n where
  toFun := iota n
  map_add' z w := iota_add z w n
  map_smul' r z := iota_smul r z n

theorem iota_mul (z w : O) : ∀ n, iota n (z * w) = iota n z * iota n w
  | 0 => rfl
  | n + 1 => by
    change mk (iota n (z * w)) 0 = mk (iota n z) 0 * mk (iota n w) 0
    rw [iota_mul z w n, mk_mul_mk]
    simp

theorem iota_one : ∀ n, iota n 1 = 1
  | 0 => rfl
  | n + 1 => by
    change mk (iota n 1) 0 = 1
    rw [iota_one n]
    rfl

theorem dot_iota (z w : O) : ∀ n, dot (2 + n + 1) (iota n z) (iota n w) = dot 3 z w
  | 0 => rfl
  | n + 1 => by
    change dot (2 + n + 1) (iota n z) (iota n w) + dot (2 + n + 1) 0 0 = dot 3 z w
    rw [dot_iota z w n, dot_zero_left, add_zero]

theorem mem_blocks_iota {S : Submodule ℝ O} (z : O) : ∀ n, iota n z ∈ blocks S n ↔ z ∈ S
  | 0 => Iff.rfl
  | n + 1 => by
    change iota n z ∈ blocks S n ∧ (0 : Lvl n) ∈ blocks S n ↔ z ∈ S
    rw [mem_blocks_iota z n, and_iff_left (Submodule.zero_mem _)]

theorem blocks_injective {S T : Submodule ℝ O} {n : ℕ} (h : blocks S n = blocks T n) : S = T := by
  ext z
  rw [← mem_blocks_iota z n, ← mem_blocks_iota z n, h]

/-! ## The scalar copy of level n -/

/-- A coefficient of level `n` in the real parts of the octonion coordinates. -/
def up : (n : ℕ) → Tower ℝ n → Lvl n
  | 0, r => base r • (1 : O)
  | n + 1, ⟨a, b⟩ => mk (up n a) (up n b)

theorem up_mk {n : ℕ} (a b : Tower ℝ n) : up (n + 1) (mk a b) = mk (up n a) (up n b) := rfl

theorem up_add : ∀ n (a b : Tower ℝ n), up n (a + b) = up n a + up n b
  | 0, a, b => by change base (a + b) • (1 : O) = base a • 1 + base b • 1; rw [base_add, add_smul]
  | n + 1, ⟨a, b⟩, ⟨c, d⟩ => by
    change mk (up n (a + c)) (up n (b + d)) = mk (up n a) (up n b) + mk (up n c) (up n d)
    rw [up_add n a c, up_add n b d, add_mk]

theorem up_smul : ∀ n (r : ℝ) (a : Tower ℝ n), up n (r • a) = r • up n a
  | 0, r, a => by change base (r • a) • (1 : O) = r • base a • 1; rw [base_smul, mul_smul]
  | n + 1, r, ⟨a, b⟩ => by
    change mk (up n (r • a)) (up n (r • b)) = r • mk (up n a) (up n b)
    rw [up_smul n r a, up_smul n r b, smul_mk]

def upL (n : ℕ) : Tower ℝ n →ₗ[ℝ] Lvl n where
  toFun := up n
  map_add' := up_add n
  map_smul' := up_smul n

theorem up_zero (n : ℕ) : up n 0 = 0 := (upL n).map_zero

theorem up_neg (n : ℕ) (a : Tower ℝ n) : up n (-a) = -up n a := (upL n).map_neg a

theorem up_sub (n : ℕ) (a b : Tower ℝ n) : up n (a - b) = up n a - up n b := (upL n).map_sub a b

theorem up_one : ∀ n, up n 1 = 1
  | 0 => by change base 1 • (1 : O) = 1; rw [base_one, one_smul]
  | n + 1 => by
    change mk (up n 1) (up n 0) = 1
    rw [up_one n, up_zero]
    rfl

theorem up_star : ∀ n (a : Tower ℝ n), up n (star a) = star (up n a)
  | 0, a => by
    change base (star a) • (1 : O) = star (base a • (1 : O))
    rw [star_smul', star_one, base_star]
  | n + 1, ⟨a, b⟩ => by
    change mk (up n (star a)) (up n (-b)) = star (mk (up n a) (up n b))
    rw [up_star n a, up_neg, star_mk]

theorem up_mul : ∀ n (a b : Tower ℝ n), up n (a * b) = up n a * up n b
  | 0, a, b => by
    change base (a * b) • (1 : O) = (base a • (1 : O)) * (base b • (1 : O))
    rw [smul_mul_assoc', mul_smul_comm', one_mul, smul_smul, base_mul, mul_comm]
  | n + 1, ⟨a, b⟩, ⟨c, d⟩ => by
    change up (n + 1) (mk (a * c - star d * b) (d * a + b * star c)) =
      mk (up n a) (up n b) * mk (up n c) (up n d)
    rw [up_mk, mk_mul_mk, up_sub, up_add, up_mul n, up_mul n, up_mul n, up_mul n, up_star,
      up_star]

theorem dot_up : ∀ n (a b : Tower ℝ n), dot (2 + n + 1) (up n a) (up n b) = dot n a b
  | 0, a, b => by
    change dot 3 (base a • (1 : O)) (base b • (1 : O)) = base a * base b
    rw [dot_smul_left, dot_smul_right, dot_one_right, re_one, mul_one, mul_comm]
  | n + 1, ⟨a, b⟩, ⟨c, d⟩ => by
    change dot (2 + n + 1) (up n a) (up n c) + dot (2 + n + 1) (up n b) (up n d) =
      dot n a c + dot n b d
    rw [dot_up n a c, dot_up n b d]

theorem up_injective (n : ℕ) : Function.Injective (up n) := by
  intro a b h
  have h₀ : up n (a - b) = 0 := by rw [up_sub, h, sub_self]
  have d := dot_up n (a - b) (a - b)
  rw [h₀, dot_zero_left] at d
  exact sub_eq_zero.mp (eq_zero_of_dot_self_eq_zero (fun t : ℝ => mul_self_nonneg t) d.symm)

theorem mem_blocks_one_iff : ∀ n (z : Lvl n), z ∈ blocks (ℝ ∙ (1 : O)) n ↔ ∃ c, up n c = z
  | 0, z => by
    change z ∈ ℝ ∙ (1 : O) ↔ ∃ c : Tower ℝ 0, base c • (1 : O) = z
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨base c, h⟩⟩
  | n + 1, ⟨x, y⟩ => by
    change (x ∈ blocks _ n ∧ y ∈ blocks _ n) ↔ ∃ c, up (n + 1) c = mk x y
    rw [mem_blocks_one_iff n x, mem_blocks_one_iff n y]
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      exact ⟨mk a b, rfl⟩
    · rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨rfl, rfl⟩ := mk_inj.mp h
      exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

theorem blocks_one_eq_range (n : ℕ) : blocks (ℝ ∙ (1 : O)) n = LinearMap.range (upL n) := by
  ext z
  rw [mem_blocks_one_iff, LinearMap.mem_range]
  rfl

/-! ## Multiples of one octonion -/

/-- The element whose octonion coordinates are multiples of `z` with
coefficients `c`, twisted by conjugation in each upper half. -/
def tens : (n : ℕ) → O → Tower ℝ n → Lvl n
  | 0, z, r => base r • z
  | n + 1, z, ⟨a, b⟩ => mk (tens n z a) (tens n z (star b))

theorem tens_mk {n : ℕ} (z : O) (a b : Tower ℝ n) :
    tens (n + 1) z (mk a b) = mk (tens n z a) (tens n z (star b)) := rfl

theorem tens_add_right : ∀ n (z : O) (a b : Tower ℝ n), tens n z (a + b) = tens n z a + tens n z b
  | 0, z, a, b => by change base (a + b) • z = base a • z + base b • z; rw [base_add, add_smul]
  | n + 1, z, ⟨a, b⟩, ⟨c, d⟩ => by
    change mk (tens n z (a + c)) (tens n z (star (b + d))) =
      mk (tens n z a) (tens n z (star b)) + mk (tens n z c) (tens n z (star d))
    rw [star_add, tens_add_right n z a c, tens_add_right n z (star b) (star d), add_mk]

theorem tens_smul_right : ∀ n (z : O) (r : ℝ) (a : Tower ℝ n), tens n z (r • a) = r • tens n z a
  | 0, z, r, a => by change base (r • a) • z = r • base a • z; rw [base_smul, mul_smul]
  | n + 1, z, r, ⟨a, b⟩ => by
    change mk (tens n z (r • a)) (tens n z (star (r • b))) = r • mk (tens n z a) (tens n z (star b))
    rw [star_smul', tens_smul_right n z r a, tens_smul_right n z r (star b), smul_mk]

theorem tens_add_left : ∀ n (z w : O) (a : Tower ℝ n), tens n (z + w) a = tens n z a + tens n w a
  | 0, z, w, a => smul_add (base a) z w
  | n + 1, z, w, ⟨a, b⟩ => by
    change mk (tens n (z + w) a) (tens n (z + w) (star b)) =
      mk (tens n z a) (tens n z (star b)) + mk (tens n w a) (tens n w (star b))
    rw [tens_add_left n z w a, tens_add_left n z w (star b), add_mk]

theorem tens_smul_left : ∀ n (r : ℝ) (z : O) (a : Tower ℝ n), tens n (r • z) a = r • tens n z a
  | 0, r, z, a => smul_comm (base a) r z
  | n + 1, r, z, ⟨a, b⟩ => by
    change mk (tens n (r • z) a) (tens n (r • z) (star b)) = r • mk (tens n z a) (tens n z (star b))
    rw [tens_smul_left n r z a, tens_smul_left n r z (star b), smul_mk]

def tensL (n : ℕ) (z : O) : Tower ℝ n →ₗ[ℝ] Lvl n where
  toFun := tens n z
  map_add' := tens_add_right n z
  map_smul' := tens_smul_right n z

def tensR (n : ℕ) (c : Tower ℝ n) : O →ₗ[ℝ] Lvl n where
  toFun z := tens n z c
  map_add' z w := tens_add_left n z w c
  map_smul' r z := tens_smul_left n r z c

theorem tens_zero_right (n : ℕ) (z : O) : tens n z 0 = 0 := (tensL n z).map_zero
theorem tens_neg_right (n : ℕ) (z : O) (a : Tower ℝ n) : tens n z (-a) = -tens n z a :=
  (tensL n z).map_neg a
theorem tens_sub_right (n : ℕ) (z : O) (a b : Tower ℝ n) :
    tens n z (a - b) = tens n z a - tens n z b := (tensL n z).map_sub a b
theorem tens_zero_left (n : ℕ) (a : Tower ℝ n) : tens n 0 a = 0 := (tensR n a).map_zero
theorem tens_neg_left (n : ℕ) (z : O) (a : Tower ℝ n) : tens n (-z) a = -tens n z a :=
  (tensR n a).map_neg z

theorem tens_one_right : ∀ n (z : O), tens n z 1 = iota n z
  | 0, z => by change base 1 • z = z; rw [base_one, one_smul]
  | n + 1, z => by
    change mk (tens n z 1) (tens n z (star 0)) = mk (iota n z) 0
    rw [tens_one_right n z, star_zero, tens_zero_right]

theorem star_tens {z : O} (hz : re 3 z = 0) : ∀ n (c : Tower ℝ n), star (tens n z c) = -tens n z c
  | 0, c => by
    change star (base c • z) = -(base c • z)
    rw [star_smul', star_eq_neg_of_re_eq_zero hz, smul_neg]
  | n + 1, ⟨a, b⟩ => by
    change star (mk (tens n z a) (tens n z (star b))) = -mk (tens n z a) (tens n z (star b))
    rw [star_mk, star_tens hz n a, neg_mk]

theorem dot_tens (z w : O) : ∀ n (c d : Tower ℝ n),
    dot (2 + n + 1) (tens n z c) (tens n w d) = dot 3 z w * dot n c d
  | 0, c, d => by
    change dot 3 (base c • z) (base d • w) = dot 3 z w * (base c * base d)
    rw [dot_smul_left, dot_smul_right]
    ring
  | n + 1, ⟨a, b⟩, ⟨c, d⟩ => by
    change dot (2 + n + 1) (tens n z a) (tens n w c) +
        dot (2 + n + 1) (tens n z (star b)) (tens n w (star d)) =
      dot 3 z w * (dot n a c + dot n b d)
    rw [dot_tens z w n a c, dot_tens z w n (star b) (star d), dot_star_star]
    ring

theorem dot_tens_up {z : O} (hz : re 3 z = 0) : ∀ n (c d : Tower ℝ n),
    dot (2 + n + 1) (tens n z c) (up n d) = 0
  | 0, c, d => by
    change dot 3 (base c • z) (base d • (1 : O)) = 0
    rw [dot_smul_left, dot_smul_right, dot_one_right, hz, mul_zero, mul_zero]
  | n + 1, ⟨a, b⟩, ⟨c, d⟩ => by
    change dot (2 + n + 1) (tens n z a) (up n c) + dot (2 + n + 1) (tens n z (star b)) (up n d) = 0
    rw [dot_tens_up hz n, dot_tens_up hz n, add_zero]

theorem mem_blocks_span_iff (v : O) : ∀ n (z : Lvl n), z ∈ blocks (ℝ ∙ v) n ↔ ∃ c, tens n v c = z
  | 0, z => by
    change z ∈ ℝ ∙ v ↔ ∃ c : Tower ℝ 0, base c • v = z
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨base c, h⟩⟩
  | n + 1, ⟨x, y⟩ => by
    change (x ∈ blocks _ n ∧ y ∈ blocks _ n) ↔ ∃ c, tens (n + 1) v c = mk x y
    rw [mem_blocks_span_iff v n x, mem_blocks_span_iff v n y]
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      exact ⟨mk a (star b), by rw [tens_mk, star_star]⟩
    · rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨rfl, rfl⟩ := mk_inj.mp h
      exact ⟨⟨a, rfl⟩, ⟨star b, rfl⟩⟩

theorem tens_mem_blocks {S : Submodule ℝ O} {z : O} (hz : z ∈ S) (n : ℕ) (c : Tower ℝ n) :
    tens n z c ∈ blocks S n :=
  blocks_mono ((Submodule.span_singleton_le_iff_mem z S).mpr hz) n
    ((mem_blocks_span_iff z n _).mpr ⟨c, rfl⟩)

theorem up_mem_blocks {S : Submodule ℝ O} (h : (1 : O) ∈ S) (n : ℕ) (c : Tower ℝ n) :
    up n c ∈ blocks S n :=
  blocks_mono ((Submodule.span_singleton_le_iff_mem 1 S).mpr h) n
    ((mem_blocks_one_iff n _).mpr ⟨c, rfl⟩)

theorem tens_injective {z : O} (hz : z ≠ 0) (n : ℕ) : Function.Injective (tens n z) := by
  intro a b h
  have h₀ : tens n z (a - b) = 0 := by rw [tens_sub_right, h, sub_self]
  have d := dot_tens z z n (a - b) (a - b)
  rw [h₀, dot_zero_left] at d
  have hz' : dot 3 z z ≠ 0 := dot_self_ne_zero (fun t : ℝ => mul_self_nonneg t) hz
  have : dot n (a - b) (a - b) = 0 := by
    rcases mul_eq_zero.mp d.symm with h | h
    · exact absurd h hz'
    · exact h
  exact sub_eq_zero.mp (eq_zero_of_dot_self_eq_zero (fun t : ℝ => mul_self_nonneg t) this)

/-! ## Products with the scalar copy -/

theorem iota_mul_up_and {z : O} (hz : re 3 z = 0) : ∀ n (c : Tower ℝ n),
    iota n z * up n c = tens n z c ∧ up n c * iota n z = tens n z (star c)
  | 0, c => by
    change z * (base c • (1 : O)) = base c • z ∧ (base c • (1 : O)) * z = base (star c) • z
    rw [mul_smul_comm', mul_one, smul_mul_assoc', one_mul, base_star]
    exact ⟨rfl, rfl⟩
  | n + 1, ⟨a, b⟩ => by
    have hs : star (iota n z) = -iota n z := by
      rw [← tens_one_right, star_tens hz]
    obtain ⟨ha, ha'⟩ := iota_mul_up_and hz n a
    obtain ⟨hb, hb'⟩ := iota_mul_up_and hz n b
    change mk (iota n z) 0 * mk (up n a) (up n b) = mk (tens n z a) (tens n z (star b)) ∧
      mk (up n a) (up n b) * mk (iota n z) 0 = tens (n + 1) z (mk (star a) (-b))
    rw [tens_mk, mk_mul_mk, mk_mul_mk]
    simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_add, star_zero, hs, mul_neg,
      ha, hb', ha', star_neg, tens_neg_right]
    exact ⟨trivial, trivial⟩

theorem iota_mul_up {z : O} (hz : re 3 z = 0) (n : ℕ) (c : Tower ℝ n) :
    iota n z * up n c = tens n z c := (iota_mul_up_and hz n c).1

/-! ## The coefficient rule for products -/

/-- The coefficient of the product of two pure multiples with anticommuting octonions. -/
def coeffMul : (n : ℕ) → Tower ℝ n → Tower ℝ n → Tower ℝ n
  | 0, r, s => r * s
  | n + 1, ⟨a, b⟩, ⟨c, d⟩ =>
    mk (coeffMul n a c - coeffMul n (star d) (star b))
      (star (-coeffMul n (star d) a - coeffMul n (star b) c))

theorem coeffMul_mk {n : ℕ} (a b c d : Tower ℝ n) :
    coeffMul (n + 1) (mk a b) (mk c d) =
      mk (coeffMul n a c - coeffMul n (star d) (star b))
        (star (-coeffMul n (star d) a - coeffMul n (star b) c)) := rfl

theorem tens_mul_tens : ∀ n {x y : O}, re 3 x = 0 → re 3 y = 0 → x * y = -(y * x) →
    ∀ a b : Tower ℝ n, tens n x a * tens n y b = tens n (x * y) (coeffMul n a b)
  | 0, x, y, _, _, _, a, b => by
    change (base a • x) * (base b • y) = base (a * b) • (x * y)
    rw [smul_mul_assoc', mul_smul_comm', smul_smul, base_mul]
  | n + 1, x, y, hx, hy, hxy, ⟨a, b⟩, ⟨c, d⟩ => by
    have hyx : y * x = -(x * y) := by rw [hxy, neg_neg]
    change mk (tens n x a) (tens n x (star b)) * mk (tens n y c) (tens n y (star d)) =
      tens (n + 1) (x * y) (coeffMul (n + 1) (mk a b) (mk c d))
    rw [coeffMul_mk, tens_mk, star_star, mk_mul_mk, star_tens hy, star_tens hy]
    simp only [neg_mul, mul_neg, tens_mul_tens n hx hy hxy, tens_mul_tens n hy hx hyx, hyx,
      tens_neg_left, tens_sub_right, tens_neg_right, mk_inj]
    constructor <;> abel

theorem coeffMul_neg_neg : ∀ n (a b : Tower ℝ n), coeffMul n (-a) (-b) = coeffMul n a b
  | 0, a, b => neg_mul_neg (base a) (base b)
  | n + 1, ⟨a, b⟩, ⟨c, d⟩ => by
    change coeffMul (n + 1) (mk (-a) (-b)) (mk (-c) (-d)) = coeffMul (n + 1) (mk a b) (mk c d)
    rw [coeffMul_mk, coeffMul_mk, star_neg, star_neg, coeffMul_neg_neg n, coeffMul_neg_neg n,
      coeffMul_neg_neg n, coeffMul_neg_neg n]

/-! ## Coefficient extraction -/

/-- The coefficient of the octonion `p` in each coordinate, inverting `tens`
against a dual vector. -/
def coeffAt (p : O) : (n : ℕ) → Lvl n → Tower ℝ n
  | 0, z => (dot 3 z p : ℝ)
  | n + 1, ⟨x, y⟩ => mk (coeffAt p n x) (star (coeffAt p n y))

theorem coeffAt_add (p : O) : ∀ n (z w : Lvl n), coeffAt p n (z + w) = coeffAt p n z + coeffAt p n w
  | 0, z, w => dot_add_left 3 z w p
  | n + 1, ⟨x, y⟩, ⟨u, v⟩ => by
    change mk (coeffAt p n (x + u)) (star (coeffAt p n (y + v))) =
      mk (coeffAt p n x) (star (coeffAt p n y)) + mk (coeffAt p n u) (star (coeffAt p n v))
    rw [coeffAt_add p n x u, coeffAt_add p n y v, star_add, add_mk]

theorem coeffAt_tens (p z : O) : ∀ n (c : Tower ℝ n), coeffAt p n (tens n z c) = dot 3 z p • c
  | 0, c => by
    change dot 3 (base c • z) p = dot 3 z p * base c
    rw [dot_smul_left, mul_comm]
  | n + 1, ⟨a, b⟩ => by
    change mk (coeffAt p n (tens n z a)) (star (coeffAt p n (tens n z (star b)))) =
      dot 3 z p • mk a b
    rw [coeffAt_tens p z n a, coeffAt_tens p z n (star b), star_smul', star_star, smul_mk]

/-- The octonion paired with the coefficient `θ`, adjoint to `tens · θ`. -/
def pairWith : (n : ℕ) → Tower ℝ n → Lvl n → O
  | 0, θ, z => base θ • z
  | n + 1, ⟨θ₁, θ₂⟩, ⟨x, y⟩ => pairWith n θ₁ x + pairWith n (star θ₂) y

theorem pairWith_add : ∀ n (θ : Tower ℝ n) (z w : Lvl n),
    pairWith n θ (z + w) = pairWith n θ z + pairWith n θ w
  | 0, θ, z, w => smul_add (base θ) z w
  | n + 1, ⟨θ₁, θ₂⟩, ⟨x, y⟩, ⟨u, v⟩ => by
    change pairWith n θ₁ (x + u) + pairWith n (star θ₂) (y + v) =
      (pairWith n θ₁ x + pairWith n (star θ₂) y) + (pairWith n θ₁ u + pairWith n (star θ₂) v)
    rw [pairWith_add n θ₁ x u, pairWith_add n (star θ₂) y v]
    abel

theorem pairWith_smul : ∀ n (θ : Tower ℝ n) (r : ℝ) (z : Lvl n),
    pairWith n θ (r • z) = r • pairWith n θ z
  | 0, θ, r, z => smul_comm (base θ) r z
  | n + 1, ⟨θ₁, θ₂⟩, r, ⟨x, y⟩ => by
    change pairWith n θ₁ (r • x) + pairWith n (star θ₂) (r • y) =
      r • (pairWith n θ₁ x + pairWith n (star θ₂) y)
    rw [pairWith_smul n θ₁ r x, pairWith_smul n (star θ₂) r y, smul_add]

def pairWithL (n : ℕ) (θ : Tower ℝ n) : Lvl n →ₗ[ℝ] O where
  toFun := pairWith n θ
  map_add' := pairWith_add n θ
  map_smul' := pairWith_smul n θ

theorem pairWith_tens (z : O) : ∀ n (θ c : Tower ℝ n), pairWith n θ (tens n z c) = dot n c θ • z
  | 0, θ, c => by
    change base θ • (base c • z) = (base c * base θ) • z
    rw [smul_smul, mul_comm]
  | n + 1, ⟨θ₁, θ₂⟩, ⟨a, b⟩ => by
    change pairWith n θ₁ (tens n z a) + pairWith n (star θ₂) (tens n z (star b)) =
      (dot n a θ₁ + dot n b θ₂) • z
    rw [pairWith_tens z n θ₁ a, pairWith_tens z n (star θ₂) (star b), dot_star_star, add_smul]

/-! ## Spanning by basis multiples -/

theorem mk_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → Tower ℝ k) :
    (mk (∑ i ∈ s, f i) (∑ i ∈ s, g i) : Tower ℝ (k + 1)) = ∑ i ∈ s, mk (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      ← ih, add_mk]

theorem exists_tens_sum : ∀ n (z : Lvl n), ∃ c : BitVec 3 → Tower ℝ n,
    z = ∑ i, tens n (e ℝ 3 i) (c i)
  | 0, z => by
    refine ⟨fun i => ((basis ℝ 3).repr z i : ℝ), ?_⟩
    conv_lhs => rw [← (basis ℝ 3).sum_repr z]
    simp only [basis_apply]
    rfl
  | n + 1, ⟨x, y⟩ => by
    obtain ⟨a, ha⟩ := exists_tens_sum n x
    obtain ⟨b, hb⟩ := exists_tens_sum n y
    refine ⟨fun i => mk (a i) (star (b i)), ?_⟩
    change mk x y = ∑ i, tens (n + 1) (e ℝ 3 i) (mk (a i) (star (b i)))
    simp only [tens_mk, star_star]
    rw [← mk_sum, ← ha, ← hb]

end CayleyDickson.Tower.Coordinates
