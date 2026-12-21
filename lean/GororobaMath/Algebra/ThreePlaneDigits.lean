/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Three-plane INT8 digit arithmetic of a modular matrix product

The CUDA product `DeviceArithmetic3.mm` of gororoba-quantum maps each residue of [0, p) to its
balanced value v, splits v into digits h, l and s = h + l with v = 128 h + l, multiplies the three
digit planes with INT8 tensor-core products into INT32 accumulators, and recombines the three
accumulators modulo p. The definitions below mirror the device code of
gororoba-quantum commit 91cf42d42, `gororoba_quantum/modular_echelon_gpu.py` (sha256
5fc2a14f889cfe631fd28ab7ed482c3b70a1433848f4a4acf1a813a2108c4b6e); C `/` and `%` on `int`
truncate toward zero and are modeled by `Int.tdiv` and `Int.tmod`.

The statements cover the digit split (`split_spec`, `split_bound`), the exact modulus
range of the INT8 digits (`int8_iff`: p ≤ 32513), the three-product identity over any ring
(`three_product`), the accumulator bound for an inner dimension of at most 65536
(`acc_bound` and its tight 128 companion), the INT32 range of every intermediate of the
recombination (`combine_int32`), and the end-to-end result `kernel_product`: the device output
is the residue of the integer product.
-/

@[expose] public section

namespace ThreePlane

/-- `modp3` of `_KERNELS3` (that file):
`x %= P; return x < 0 ? x + P : x;` -/
def modp (p x : ℤ) : ℤ := if x.tmod p < 0 then x.tmod p + p else x.tmod p

/-- The balancing step `if (v > P / 2) v -= P;` of `split3_k` (that file). -/
def balance (p v : ℤ) : ℤ := if v > p.tdiv 2 then v - p else v

/-- The digits (h, l, s) that `split3_k` writes for the balanced value v
(that file); `three_plane_digits` of the same file is its Python mirror. -/
def split (v : ℤ) : ℤ × ℤ × ℤ :=
  let q₀ := if 0 ≤ v then v.tdiv 128 else -((127 - v).tdiv 128)
  let r₀ := v - 128 * q₀
  if q₀ + r₀ > 127 then (q₀ + 1, r₀ - 128, (q₀ + 1) + (r₀ - 128)) else (q₀, r₀, q₀ + r₀)

/-- The range of a `signed char`. -/
def InInt8 (z : ℤ) : Prop := -128 ≤ z ∧ z ≤ 127

/-- The range of a 32-bit `int`. -/
def InInt32 (z : ℤ) : Prop := -2 ^ 31 ≤ z ∧ z < 2 ^ 31

/-- The value `v` of `combine3_k` before the mode update (that file);
`W14` is `(16384).tmod p`. -/
def combine (p hh ll ss : ℤ) : ℤ :=
  let h := modp p hh; let l := modp p ll; let s := modp p ss
  let x := modp p (s - h - l)
  ((h * (16384 : ℤ).tmod p).tmod p + x * 128 + l).tmod p

/-- Mode 1 of `combine3_k` (that file): `d = dst[o] - v; dst[o] = d < 0 ? d + P : d`. -/
def subUpdate (p d v : ℤ) : ℤ := if d - v < 0 then d - v + p else d - v

/-- Mode 2 of `combine3_k` (that file): `d = dst[o] + v; dst[o] = d >= P ? d - P : d`. -/
def addUpdate (p d v : ℤ) : ℤ := if d + v ≥ p then d + v - p else d + v

/-! ## Division and remainder -/

/-- The truncating quotient of `split3_k` is floor division by 128. -/
theorem quotient_eq_floor (v : ℤ) :
    (if 0 ≤ v then v.tdiv 128 else -((127 - v).tdiv 128)) = v / 128 := by
  split_ifs with hv
  · exact Int.tdiv_eq_ediv_of_nonneg hv
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega

/-- `modp` is the Euclidean remainder for a positive modulus. -/
theorem modp_eq {p : ℤ} (hp : 0 < p) (x : ℤ) : modp p x = x % p := by
  unfold modp
  have h1 := Int.tmod_eq_emod (a := x) (b := p)
  have hn : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hp.le
  have h2 := Int.emod_nonneg x hp.ne'
  have h3 := Int.emod_lt_of_pos x hp
  split_ifs at h1 with hc
  · clear hc
    split_ifs <;> omega
  · rw [hn] at h1
    clear hc
    split_ifs <;> omega

/-! ## The digit split -/

/-- The digits in terms of floor quotient and remainder. -/
theorem split_eq (v : ℤ) : split v =
    if v / 128 + v % 128 > 127 then (v / 128 + 1, v % 128 - 128, v / 128 + v % 128 - 127)
    else (v / 128, v % 128, v / 128 + v % 128) := by
  by_cases hv : 0 ≤ v
  · have hq : v.tdiv 128 = v / 128 := Int.tdiv_eq_ediv_of_nonneg hv
    simp only [split]
    split_ifs <;> simp only [Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  · have hq : (127 - v).tdiv 128 = (127 - v) / 128 := Int.tdiv_eq_ediv_of_nonneg (by omega)
    simp only [split]
    split_ifs <;> simp only [Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The digits reconstruct the value, and the third digit is the sum of the first two. -/
theorem split_spec (v : ℤ) :
    v = 128 * (split v).1 + (split v).2.1 ∧ (split v).2.2 = (split v).1 + (split v).2.1 := by
  rw [split_eq]
  split_ifs <;> (try dsimp only) <;> constructor <;> omega

/-- On [-16256, 16256] every digit has magnitude at most 127. -/
theorem split_bound {v : ℤ} (hv : |v| ≤ 16256) :
    |(split v).1| ≤ 127 ∧ |(split v).2.1| ≤ 127 ∧ |(split v).2.2| ≤ 127 := by
  rw [abs_le] at hv
  rw [split_eq]
  split_ifs <;> (try dsimp only) <;> simp only [abs_le] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- Balancing a residue of a modulus 2 ≤ p ≤ 32513 lands in [-16256, 16256] and keeps its class. -/
theorem balance_spec {p v : ℤ} (hp : 2 ≤ p) (hp' : p ≤ 32513) (hv : 0 ≤ v) (hvp : v < p) :
    |balance p v| ≤ 16256 ∧ balance p v ≡ v [ZMOD p] := by
  have h2 : p.tdiv 2 = p / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  unfold balance
  rw [h2]
  split_ifs with h
  · refine ⟨by rw [abs_le]; constructor <;> omega, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by ring⟩
  · exact ⟨by rw [abs_le]; constructor <;> omega, Int.ModEq.refl v⟩

/-- Every residue of p has all three digits in the INT8 range exactly when p ≤ 32513; at
p = 32514 the residue 16257 has h = 128. -/
theorem int8_iff {p : ℤ} (hp : 2 ≤ p) :
    (∀ v, 0 ≤ v → v < p → InInt8 (split (balance p v)).1 ∧ InInt8 (split (balance p v)).2.1 ∧
      InInt8 (split (balance p v)).2.2) ↔ p ≤ 32513 := by
  constructor
  · intro hall
    by_contra hc
    have hb : balance p 16257 = 16257 := by
      unfold balance
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
      split_ifs <;> omega
    have h := (hall 16257 (by norm_num) (by omega)).1
    rw [hb, split_eq] at h
    unfold InInt8 at h
    split_ifs at h <;> (try dsimp only at h) <;> omega
  · intro hp' v hv hvp
    obtain ⟨h1, h2, h3⟩ := split_bound (balance_spec hp hp' hv hvp).1
    rw [abs_le] at h1 h2 h3
    unfold InInt8
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-! ## The three products -/

/-- With x = 128 Hx + Lx and y = 128 Hy + Ly, three products give x y. -/
theorem three_product {R : Type*} [Ring R] {m k n : Type*} [Fintype k]
    (Hx Lx : Matrix m k R) (Hy Ly : Matrix k n R) :
    ((128 : ℤ) • Hx + Lx) * ((128 : ℤ) • Hy + Ly) =
      (16384 : ℤ) • (Hx * Hy) + (128 : ℤ) • ((Hx + Lx) * (Hy + Ly) - Hx * Hy - Lx * Ly) +
        Lx * Ly := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- The accumulator bound 127 · 127 · 65536 lies below 2 ^ 30. -/
theorem acc_const_lt : (1057030144 : ℤ) < 2 ^ 30 := by norm_num

/-- An inner product of at most 65536 terms with factors of magnitude at most 127. -/
theorem acc_bound {k : ℕ} (hk : k ≤ 65536) (a b : Fin k → ℤ)
    (ha : ∀ i, |a i| ≤ 127) (hb : ∀ i, |b i| ≤ 127) :
    |∑ i, a i * b i| ≤ 1057030144 := by
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, (16129 : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        calc |a i| * |b i| ≤ 127 * 127 := mul_le_mul (ha i) (hb i) (abs_nonneg _) (by norm_num)
          _ = 16129 := by norm_num
    _ = (k : ℤ) * 16129 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 1057030144 := by omega

/-- With digits of magnitude 128 the accumulator of 65536 terms reaches 2 ^ 30 itself. -/
theorem acc_bound_128_tight :
    ∑ i : Fin 65536, (fun _ : Fin 65536 => (-128 : ℤ)) i * (fun _ : Fin 65536 => (-128 : ℤ)) i =
      2 ^ 30 := by
  change ∑ _i : Fin 65536, ((-128 : ℤ) * -128) = 2 ^ 30
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ## Recombination -/

/-- The recombination value is the residue of 2 ^ 14 HH + 2 ^ 7 (SS - HH - LL) + LL. -/
theorem combine_eq {p : ℤ} (hp : 1 ≤ p) (hh ll ss : ℤ) :
    combine p hh ll ss = (16384 * hh + 128 * (ss - hh - ll) + ll) % p := by
  have hp0 : 0 < p := by omega
  unfold combine
  simp only [modp_eq hp0]
  have hW : (16384 : ℤ).tmod p = 16384 % p := Int.tmod_eq_emod_of_nonneg (by norm_num)
  rw [hW]
  have hn1 : 0 ≤ hh % p * (16384 % p) :=
    mul_nonneg (Int.emod_nonneg _ hp0.ne') (Int.emod_nonneg _ hp0.ne')
  rw [Int.tmod_eq_emod_of_nonneg hn1]
  have hn2 : 0 ≤ hh % p * (16384 % p) % p + (ss % p - hh % p - ll % p) % p * 128 + ll % p := by
    have := Int.emod_nonneg (hh % p * (16384 % p)) hp0.ne'
    have := Int.emod_nonneg (ss % p - hh % p - ll % p) hp0.ne'
    have := Int.emod_nonneg ll hp0.ne'
    omega
  rw [Int.tmod_eq_emod_of_nonneg hn2]
  have e1 : hh % p * (16384 % p) % p ≡ hh * 16384 [ZMOD p] :=
    (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _))
  have e2 : (ss % p - hh % p - ll % p) % p ≡ ss - hh - ll [ZMOD p] :=
    (Int.mod_modEq _ _).trans (((Int.mod_modEq _ _).sub (Int.mod_modEq _ _)).sub
      (Int.mod_modEq _ _))
  have e3 := (e1.add (e2.mul_right 128)).add (Int.mod_modEq ll p)
  have hr : hh * 16384 + (ss - hh - ll) * 128 + ll = 16384 * hh + 128 * (ss - hh - ll) + ll := by
    ring
  rw [hr] at e3
  exact e3

/-- Every intermediate value of `combine3_k` before the mode update, in evaluation order:
the three truncated remainders and the three `modp3` values of the accumulators, the partial
difference s - h, the cross difference s - h - l, its truncated remainder and its `modp3` value
x, `W14`, the product h · W14, its truncated remainder, the product x · 128, the two partial
sums and the result. -/
def combineSteps (p hh ll ss : ℤ) : List ℤ :=
  let h := modp p hh; let l := modp p ll; let s := modp p ss
  let x := modp p (s - h - l); let w := (16384 : ℤ).tmod p
  [hh.tmod p, ll.tmod p, ss.tmod p, h, l, s, s - h, s - h - l, (s - h - l).tmod p, x, w, h * w,
    (h * w).tmod p, x * 128, (h * w).tmod p + x * 128, (h * w).tmod p + x * 128 + l,
    combine p hh ll ss]

/-- For 2 ≤ p ≤ 32513 and INT32 accumulators, every intermediate of the recombination is an
INT32. -/
theorem combine_int32 {p hh ll ss : ℤ} (hp : 2 ≤ p) (hp' : p ≤ 32513)
    (_h1 : InInt32 hh) (_h2 : InInt32 ll) (_h3 : InInt32 ss) :
    ∀ z ∈ combineSteps p hh ll ss, InInt32 z := by
  have hp0 : 0 < p := by omega
  have hm : ∀ x, 0 ≤ modp p x ∧ modp p x < p := fun x => by
    rw [modp_eq hp0]
    exact ⟨Int.emod_nonneg _ hp0.ne', Int.emod_lt_of_pos _ hp0⟩
  have ht : ∀ x : ℤ, -p < x.tmod p ∧ x.tmod p < p := fun x =>
    ⟨Int.lt_tmod_of_pos x hp0, Int.tmod_lt_of_pos x hp0⟩
  have hw : 0 ≤ (16384 : ℤ).tmod p ∧ (16384 : ℤ).tmod p < p := by
    rw [Int.tmod_eq_emod_of_nonneg (by norm_num)]
    exact ⟨Int.emod_nonneg _ hp0.ne', Int.emod_lt_of_pos _ hp0⟩
  have hr : 0 ≤ combine p hh ll ss ∧ combine p hh ll ss < p := by
    rw [combine_eq (by omega)]
    exact ⟨Int.emod_nonneg _ hp0.ne', Int.emod_lt_of_pos _ hp0⟩
  obtain ⟨a1, a2⟩ := hm hh
  obtain ⟨b1, b2⟩ := hm ll
  obtain ⟨c1, c2⟩ := hm ss
  obtain ⟨d1, d2⟩ := hm (modp p ss - modp p hh - modp p ll)
  obtain ⟨e1, e2⟩ := ht hh
  obtain ⟨f1, f2⟩ := ht ll
  obtain ⟨g1, g2⟩ := ht ss
  obtain ⟨i1, i2⟩ := ht (modp p ss - modp p hh - modp p ll)
  obtain ⟨w1, w2⟩ := hw
  have j1 : 0 ≤ modp p hh * (16384 : ℤ).tmod p := mul_nonneg a1 w1
  have j2 : modp p hh * (16384 : ℤ).tmod p ≤ 32512 * 32512 :=
    mul_le_mul (by omega) (by omega) w1 (by norm_num)
  obtain ⟨k1, k2⟩ := ht (modp p hh * (16384 : ℤ).tmod p)
  obtain ⟨r1, r2⟩ := hr
  have hpow : (2 : ℤ) ^ 31 = 2147483648 := by norm_num
  intro z hz
  simp only [combineSteps, List.mem_cons, List.not_mem_nil, or_false] at hz
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl :=
    hz <;> (unfold InInt32; rw [hpow]; constructor <;> omega)

/-- Modes 1 and 2 of `combine3_k` are subtraction and addition modulo p on residues. -/
theorem update_eq {p d v : ℤ} (hd : 0 ≤ d) (hdp : d < p) (hv : 0 ≤ v) (hvp : v < p) :
    subUpdate p d v = (d - v) % p ∧ addUpdate p d v = (d + v) % p := by
  constructor
  · unfold subUpdate
    split_ifs with h
    · have h1 := Int.emod_eq_of_lt (a := d - v + p) (b := p) (by omega) (by omega)
      rw [Int.add_emod_right] at h1
      exact h1.symm
    · exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · unfold addUpdate
    split_ifs with h
    · have h1 := Int.emod_eq_of_lt (a := d + v - p) (b := p) (by omega) (by omega)
      rw [← Int.add_emod_right (d + v - p) p, sub_add_cancel] at h1
      exact h1.symm
    · exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

/-- For residues of p ≤ 32513, the difference and the sum that the mode updates branch on, and
both updates, stay in the INT32 range. -/
theorem update_int32 {p d v : ℤ} (hp' : p ≤ 32513) (hd : 0 ≤ d) (hdp : d < p) (hv : 0 ≤ v)
    (hvp : v < p) :
    InInt32 (d - v) ∧ InInt32 (d + v) ∧ InInt32 (subUpdate p d v) ∧
      InInt32 (addUpdate p d v) := by
  have hpow : (2 : ℤ) ^ 31 = 2147483648 := by norm_num
  unfold subUpdate addUpdate InInt32
  rw [hpow]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (try split_ifs) <;> omega

/-- A residue of p ≤ 32513 fits in 15 bits, so its uint16 and int16 transfers are exact. -/
theorem residue_int16 {p r : ℤ} (hp' : p ≤ 32513) (_hr : 0 ≤ r) (hrp : r < p) : r < 2 ^ 15 := by
  have hpow : (2 : ℤ) ^ 15 = 32768 := by norm_num
  rw [hpow]
  omega

/-! ## The kernel product -/

/-- The digit h of a residue, the plane `h` that `split3_k` writes. -/
def digitH (p z : ℤ) : ℤ := (split (balance p z)).1

/-- The digit l of a residue, the plane `l` that `split3_k` writes. -/
def digitL (p z : ℤ) : ℤ := (split (balance p z)).2.1

/-- The digit s = h + l of a residue, the plane `s` that `split3_k` writes. -/
def digitS (p z : ℤ) : ℤ := (split (balance p z)).2.2

theorem digit_bounds {p z : ℤ} (hp : 2 ≤ p) (hp' : p ≤ 32513) (hz : 0 ≤ z) (hzp : z < p) :
    |digitH p z| ≤ 127 ∧ |digitL p z| ≤ 127 ∧ |digitS p z| ≤ 127 :=
  split_bound (balance_spec hp hp' hz hzp).1

/-- One accumulator entry of a digit product lies strictly inside ±2 ^ 30. -/
theorem acc_entry_lt {m k n : ℕ} (hk : k ≤ 65536) (A : Matrix (Fin m) (Fin k) ℤ)
    (B : Matrix (Fin k) (Fin n) ℤ) (hA : ∀ i t, |A i t| ≤ 127) (hB : ∀ t j, |B t j| ≤ 127)
    (i : Fin m) (j : Fin n) : |(A * B) i j| < 2 ^ 30 := by
  rw [Matrix.mul_apply]
  exact lt_of_le_of_lt (acc_bound hk (fun t => A i t) (fun t => B t j) (fun t => hA i t)
    (fun t => hB t j)) acc_const_lt

/-- The headline: for residue matrices x and y of a modulus 2 ≤ p ≤ 32513 and an inner
dimension k ≤ 65536, the recombined three digit products give the residue of x y, and every
accumulator entry lies strictly inside ±2 ^ 30. -/
theorem kernel_product {m k n : ℕ} {p : ℤ} (hp : 2 ≤ p) (hp' : p ≤ 32513) (hk : k ≤ 65536)
    (x : Matrix (Fin m) (Fin k) ℤ) (y : Matrix (Fin k) (Fin n) ℤ)
    (hx : ∀ i t, 0 ≤ x i t ∧ x i t < p) (hy : ∀ t j, 0 ≤ y t j ∧ y t j < p)
    (i : Fin m) (j : Fin n) :
    combine p ((x.map (digitH p) * y.map (digitH p)) i j)
        ((x.map (digitL p) * y.map (digitL p)) i j)
        ((x.map (digitS p) * y.map (digitS p)) i j) = (x * y) i j % p ∧
      |(x.map (digitH p) * y.map (digitH p)) i j| < 2 ^ 30 ∧
      |(x.map (digitL p) * y.map (digitL p)) i j| < 2 ^ 30 ∧
      |(x.map (digitS p) * y.map (digitS p)) i j| < 2 ^ 30 := by
  have bx := fun i t => digit_bounds hp hp' (hx i t).1 (hx i t).2
  have by' := fun t j => digit_bounds hp hp' (hy t j).1 (hy t j).2
  refine ⟨?_, acc_entry_lt hk _ _ (fun i t => (bx i t).1) (fun t j => (by' t j).1) i j,
    acc_entry_lt hk _ _ (fun i t => (bx i t).2.1) (fun t j => (by' t j).2.1) i j,
    acc_entry_lt hk _ _ (fun i t => (bx i t).2.2) (fun t j => (by' t j).2.2) i j⟩
  set Hx := x.map (digitH p) with hHx
  set Lx := x.map (digitL p) with hLx
  set Sx := x.map (digitS p) with hSx
  set Hy := y.map (digitH p) with hHy
  set Ly := y.map (digitL p) with hLy
  set Sy := y.map (digitS p) with hSy
  have hBx : x.map (balance p) = (128 : ℤ) • Hx + Lx := by
    ext a b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hHx, hLx,
      digitH, digitL]
    exact (split_spec _).1
  have hBy : y.map (balance p) = (128 : ℤ) • Hy + Ly := by
    ext a b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hHy, hLy,
      digitH, digitL]
    exact (split_spec _).1
  have hSx' : Sx = Hx + Lx := by
    ext a b
    simp only [Matrix.map_apply, Matrix.add_apply, hHx, hLx, hSx, digitH, digitL, digitS]
    exact (split_spec _).2
  have hSy' : Sy = Hy + Ly := by
    ext a b
    simp only [Matrix.map_apply, Matrix.add_apply, hHy, hLy, hSy, digitH, digitL, digitS]
    exact (split_spec _).2
  have key := three_product Hx Lx Hy Ly
  rw [← hBx, ← hBy, ← hSx', ← hSy'] at key
  have e : (x.map (balance p) * y.map (balance p)) i j =
      16384 * (Hx * Hy) i j + 128 * ((Sx * Sy) i j - (Hx * Hy) i j - (Lx * Ly) i j) +
        (Lx * Ly) i j := by
    rw [key]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [combine_eq (by omega), ← e]
  have hdvd : p ∣ (x * y) i j - (x.map (balance p) * y.map (balance p)) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro t _
    have dx := Int.modEq_iff_dvd.mp (balance_spec hp hp' (hx i t).1 (hx i t).2).2
    have dy := Int.modEq_iff_dvd.mp (balance_spec hp hp' (hy t j).1 (hy t j).2).2
    simp only [Matrix.map_apply]
    have hring : x i t * y t j - balance p (x i t) * balance p (y t j) =
        x i t * (y t j - balance p (y t j)) +
          balance p (y t j) * (x i t - balance p (x i t)) := by
      ring
    rw [hring]
    exact dvd_add (dvd_mul_of_dvd_right dy _) (dvd_mul_of_dvd_right dx _)
  exact Int.modEq_iff_dvd.mpr hdvd

/-! ## Chunked accumulation -/

/-- The loop of `mm` (gororoba-quantum commit 91cf42d42,
`gororoba_quantum/modular_echelon_gpu.py`, sha256
5fc2a14f889cfe631fd28ab7ed482c3b70a1433848f4a4acf1a813a2108c4b6e) over inner-dimension
chunks: the first chunk sets the residue and each later chunk adds its residue by mode 2, so
the result is the residue of the sum of the chunk products. -/
theorem chunk_fold {p : ℤ} (hp : 0 < p) (c₀ : ℤ) (cs : List ℤ) :
    cs.foldl (fun d c => addUpdate p d (c % p)) (c₀ % p) = (c₀ + cs.sum) % p := by
  induction cs generalizing c₀ with
  | nil => simp only [List.foldl_nil, List.sum_nil, add_zero]
  | cons c cs ih =>
    rw [List.foldl_cons, List.sum_cons]
    have hu : addUpdate p (c₀ % p) (c % p) = (c₀ + c) % p := by
      rw [(update_eq (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
        (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)).2, ← Int.add_emod]
    rw [hu, ih, add_assoc]

/-- Mode 2 from any residue d₀: the fold adds the residue of the sum. -/
theorem fold_add {p : ℤ} (hp : 0 < p) (cs : List ℤ) (d₀ : ℤ) (hd : 0 ≤ d₀) (hdp : d₀ < p) :
    cs.foldl (fun d c => addUpdate p d (c % p)) d₀ = (d₀ + cs.sum) % p := by
  induction cs generalizing d₀ with
  | nil =>
    rw [List.foldl_nil, List.sum_nil, add_zero]
    exact (Int.emod_eq_of_lt hd hdp).symm
  | cons c cs ih =>
    rw [List.foldl_cons, List.sum_cons]
    have hu : addUpdate p d₀ (c % p) = (d₀ + c) % p := by
      rw [(update_eq hd hdp (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)).2]
      exact (Int.ModEq.refl d₀).add (Int.mod_modEq c p)
    rw [hu, ih _ (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp), ← add_assoc]
    exact (Int.mod_modEq (d₀ + c) p).add_right cs.sum

/-- Mode 1 from any residue d₀: the fold subtracts the residue of the sum. -/
theorem fold_sub {p : ℤ} (hp : 0 < p) (cs : List ℤ) (d₀ : ℤ) (hd : 0 ≤ d₀) (hdp : d₀ < p) :
    cs.foldl (fun d c => subUpdate p d (c % p)) d₀ = (d₀ - cs.sum) % p := by
  induction cs generalizing d₀ with
  | nil =>
    rw [List.foldl_nil, List.sum_nil, sub_zero]
    exact (Int.emod_eq_of_lt hd hdp).symm
  | cons c cs ih =>
    rw [List.foldl_cons, List.sum_cons]
    have hu : subUpdate p d₀ (c % p) = (d₀ - c) % p := by
      rw [(update_eq hd hdp (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)).1]
      exact (Int.ModEq.refl d₀).sub (Int.mod_modEq c p)
    rw [hu, ih _ (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp), ← sub_sub]
    exact (Int.mod_modEq (d₀ - c) p).sub_right cs.sum

/-! ## The modes of `mm` -/

/-- One chunk step of `mm` on one output entry, given the integer product c of the chunk:
`combine3_k` turns it into its residue (`kernel_product`), which mode 0 stores, mode 1
subtracts and every other mode adds. -/
def chunkStep (p : ℤ) (mode : ℕ) (d c : ℤ) : ℤ :=
  if mode = 0 then c % p else if mode = 1 then subUpdate p d (c % p) else addUpdate p d (c % p)

/-- The mode `mm` passes for every chunk after the first: `mode if (mode != 0 or k0 == 0) else
2`, so mode 0 becomes mode 2 and every other mode stays. -/
def laterMode (mode : ℕ) : ℕ := if mode = 0 then 2 else mode

/-- `mm` on one output entry with initial value d₀ and the integer products cs of its chunks of
at most `KMAX3` inner indices: an empty inner dimension stores 0 in mode 0 and leaves the entry
otherwise. -/
def mmEntry (p : ℤ) (mode : ℕ) (d₀ : ℤ) : List ℤ → ℤ
  | [] => if mode = 0 then 0 else d₀
  | c :: cs => cs.foldl (chunkStep p (laterMode mode)) (chunkStep p mode d₀ c)

theorem chunkStep_sub (p : ℤ) : chunkStep p 1 = fun d c => subUpdate p d (c % p) := by
  funext d c
  simp [chunkStep]

theorem chunkStep_add {p : ℤ} {mode : ℕ} (h0 : mode ≠ 0) (h1 : mode ≠ 1) :
    chunkStep p mode = fun d c => addUpdate p d (c % p) := by
  funext d c
  simp [chunkStep, h0, h1]

/-- Every mode of `mm` on one output entry, from any residue d₀: mode 0 stores the residue of
the sum of the chunk products, mode 1 subtracts it and every other mode adds it. -/
theorem mmEntry_eq {p : ℤ} (hp : 0 < p) (mode : ℕ) (cs : List ℤ) (d₀ : ℤ) (hd : 0 ≤ d₀)
    (hdp : d₀ < p) :
    mmEntry p mode d₀ cs =
      if mode = 0 then cs.sum % p
      else if mode = 1 then (d₀ - cs.sum) % p else (d₀ + cs.sum) % p := by
  by_cases h0 : mode = 0
  · subst h0
    cases cs with
    | nil => simp [mmEntry]
    | cons c cs =>
      have hc : chunkStep p 0 d₀ c = c % p := by simp [chunkStep]
      have hl : chunkStep p (laterMode 0) = fun d c => addUpdate p d (c % p) :=
        chunkStep_add (by simp [laterMode]) (by simp [laterMode])
      have key : mmEntry p 0 d₀ (c :: cs) = (c + cs.sum) % p := by
        change cs.foldl (chunkStep p (laterMode 0)) (chunkStep p 0 d₀ c) = _
        rw [hl, hc, fold_add hp cs _ (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)]
        exact (Int.mod_modEq c p).add_right cs.sum
      rw [key]
      simp
  · have hl : laterMode mode = mode := by simp [laterMode, h0]
    have hfold : mmEntry p mode d₀ cs = cs.foldl (chunkStep p mode) d₀ := by
      cases cs with
      | nil => simp [mmEntry, h0]
      | cons c cs => simp [mmEntry, hl]
    rw [hfold]
    by_cases h1 : mode = 1
    · subst h1
      rw [chunkStep_sub, fold_sub hp cs d₀ hd hdp]
      simp
    · rw [chunkStep_add h0 h1, fold_add hp cs d₀ hd hdp]
      simp [h0, h1]

end ThreePlane
