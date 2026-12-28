/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.TwistInvariantForm

/-!
# Phase-referenced readout of twisted Cayley-Dickson products

Convention: `Tower R n` is the Cayley-Dickson tower over a commutative ring `R` whose star is the
identity, with basis units `Tower.e R n p` (`p : BitVec n`), trace form `Tower.dot n`, and twice
the twisted product `Tower.twMul Q x y = (x * y + y * x) + Q (x * y - y * x)`
(`GororobaMath.CayleyDickson.TwistInvariantForm`).

This module formalizes findings row `A5-755` of `gororoba-quantum`
(`scripts/a5_twist_phase_reference.py`: `probe_pair`, `column_product`, `probabilities`,
`read_column`, `gram_value`, `intensities`, and the indefinite involution `qind` of
`scripts/a5_twist_moments.py`), at every level `n ≥ 2` and instantiated at level `5` (`A_5`,
dimension `32`, reflected unit `10#5`, probe pair `(1#5, 11#5)`).

For any pure-preserving linear map `Q : Tower R n →ₗ[R] Tower R n` and distinct pure basis indices
`a, b : BitVec n` with `a ^^^ b = p`, the probe product `e a` against `e a + e b` satisfies

  `twMul Q (e a) (e a + e b) = (-2 : R) • 1 + (2 * sign n a b : R) • Q (e p)`,

so the halved product `w = -1 + (sign n a b : R) • Q (e p)` carries a fixed `-1` reference on `e 0`
and `sign n a b * Q[l, p]` on each pure unit `e l`. Comparing the squared projections onto
`(e 0 + e l)` and `(e 0 - e l)` cancels the common normalization `dot n w w` and recovers the signed
matrix entry `Q[l, p] = dot n (Q (e p)) (e l)` directly from `-(p_+ - p_-) / (2 * σ * p_0)`.

For any sign-diagonal involution `diagSignTwist ε` (`ε m ^ 2 = 1` on pure indices), every pure unit
`e u` has identical Gram trace `4 * 2 ^ n` (so `h_Q(e u) = 2 ^ n` for the halved product) and every
coordinate intensity `dot n w (e i) ^ 2` of the probe vector is independent of `ε`. At level `5`,
the identity twist and `qind` (`ε (10#5) = -1`, `+1` elsewhere) agree on all `31` pure-unit Gram
values and all `32` probe intensities, yet yield opposite phase-referenced readings `+1` and `-1`.

## Main results

* `Tower.exists_probe_pair`: every nonzero index `p : BitVec n` (`n ≥ 2`) splits as `a ^^^ b = p`
  with distinct nonzero `a, b`.
* `Tower.twMul_probe`: `twMul Q (e a) (e a + e b) = (-2) • 1 + (2 * sign n a b) • Q (e p)`.
* `Tower.phaseReadout_unnormalized`: division-free recovery law over every commutative ring `R`.
* `Tower.phaseReadout_prob_eq`: normalized probability recovery
  `-(pPlus - pMinus) / (2 * sign n a b * pZero) = dot n (Q (e p)) (e l)` over every field `K`
  with `2 ≠ 0` and `dot n w w ≠ 0`.
* `Tower.phaseReadout_twMul_eq`, `Tower.exists_probe_phaseReadout_rat`: the same recovery on the
  product `twMul Q (e a) (e a + e b)` itself, and a probe pair for every column over `ℚ`.
* `Tower.star_twMul`, `Tower.star_twMul_idPureTwist`: conjugation carries the twist by `Q` onto the
  twist by `-Q`, so a recovered sign belongs to the labeled basis and not to the isomorphism class.
* `Tower.twMul_unitGram_diagSignTwist`, `Tower.dot_probeVec_diagSignTwist_sq`: unit Gram trace and
  coordinate intensity invariance under all sign-diagonal involutions.
* `Tower.qindTwist_unitGram_eq_id`, `Tower.qindTwist_probe_intensities_eq_id`,
  `Tower.qindTwist_twMul_intensity_eq_id`, `Tower.qindTwist_phaseReadout_eq_neg_one`,
  `Tower.idTwist_phaseReadout_eq_one`: level-5 Gram-blind and
  intensity-blind separation of `I` and `qind` at `10#5` via `(1#5, 11#5)`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

section Ring

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {n : ℕ}

omit [CommRing R] [StarRing R] [TrivialStar R] in
/-- For `n ≥ 2`, every nonzero `p : BitVec n` splits as `a ^^^ b = p` with distinct nonzero
`a` and `b`. -/
theorem exists_probe_pair {n : ℕ} (hn : 2 ≤ n) {p : BitVec n} (hp : p ≠ 0#n) :
    ∃ a b : BitVec n, a ≠ 0#n ∧ b ≠ 0#n ∧ a ≠ b ∧ a ^^^ b = p := by
  have hcard : 4 ≤ Fintype.card (BitVec n) := by
    rw [card_bitVec]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  let s : Finset (BitVec n) := (Finset.univ.erase 0#n).erase p
  have hpos : 0 < s.card := by
    have h1 : (Finset.univ.erase (0#n)).card = Fintype.card (BitVec n) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hp_mem : p ∈ Finset.univ.erase (0#n) := Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩
    have h2 : s.card = (Finset.univ.erase (0#n)).card - 1 := Finset.card_erase_of_mem hp_mem
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
  have ha_ne_p : a ≠ p := (Finset.mem_erase.1 ha).1
  have ha_ne_0 : a ≠ 0#n := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
  refine ⟨a, a ^^^ p, ha_ne_0, ?_, ?_, ?_⟩
  · intro h0
    exact ha_ne_p (BitVec.xor_eq_zero_iff.1 h0)
  · intro hab
    have h0 : a ^^^ (a ^^^ p) = 0#n := by rw [← hab, BitVec.xor_self]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h0
    exact hp h0
  · rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

omit [TrivialStar R] in
/-- Linearity of `twMul Q x` in its second argument. -/
theorem twMul_add_right (Q : Tower R n →ₗ[R] Tower R n) (x y z : Tower R n) :
    twMul Q x (y + z) = twMul Q x y + twMul Q x z := by
  simp only [twMul, mul_add, add_mul]
  have hsub : x * y + x * z - (y * x + z * x) = (x * y - y * x) + (x * z - z * x) := by abel
  rw [hsub, map_add]
  abel

omit [TrivialStar R] in
/-- Twice the twisted probe product of `e a` against `e a + e b` for distinct pure basis units
`a`, `b` with `a ^^^ b = p`. -/
theorem twMul_probe (Q : Tower R n →ₗ[R] Tower R n) {a b p : BitVec n}
    (ha : a ≠ 0#n) (hb : b ≠ 0#n) (hab : a ≠ b) (hxor : a ^^^ b = p) :
    twMul Q (e R n a) (e R n a + e R n b) =
      (-2 : R) • (1 : Tower R n) + (2 * (sign n a b : R)) • Q (e R n p) := by
  rw [twMul_add_right, twMul_self, e_mul_self n ha,
    twMul_of_mul_comm_neg Q (e_mul_e_anticomm n ha hb hab), e_mul_e_sign, hxor,
    ← Int.cast_smul_eq_zsmul R, map_smul, smul_smul, smul_neg, ← neg_smul]

/-- Conjugation maps the product twisted by a pure-preserving `Q` onto the product twisted by `-Q`,
so the sign of `Q` is no invariant of the algebra up to isomorphism. -/
theorem star_twMul {Q : Tower R n →ₗ[R] Tower R n}
    (hQ : ∀ v, re n v = 0 → re n (Q v) = 0) (x y : Tower R n) :
    star (twMul Q x y) = twMul (-Q) (star x) (star y) := by
  have hre : re n (x * y - y * x) = 0 := by
    rw [re_sub, re_mul_comm, sub_self]
  have hc : star x * star y - star y * star x = x * y - y * x := by
    have h := star_eq_neg_of_re_eq_zero hre
    rw [star_sub, star_mul, star_mul] at h
    rw [← neg_sub, h, neg_neg]
  rw [twMul, twMul, hc, LinearMap.neg_apply, star_add, star_add, star_mul, star_mul,
    star_eq_neg_of_re_eq_zero (hQ _ hre), add_comm (star y * star x)]

/-- The halved probe product `-1 + sign(a, b) • Q(e (a ^^^ b))`, matching
`a5_twist_phase_reference.column_product`. -/
def probeVec (Q : Tower R n →ₗ[R] Tower R n) (a b : BitVec n) : Tower R n :=
  -(1 : Tower R n) + (sign n a b : R) • Q (e R n (a ^^^ b))

omit [TrivialStar R] in
/-- `twMul Q (e a) (e a + e b)` is twice `probeVec Q a b`. -/
theorem twMul_probe_eq_two_smul (Q : Tower R n →ₗ[R] Tower R n) {a b : BitVec n}
    (ha : a ≠ 0#n) (hb : b ≠ 0#n) (hab : a ≠ b) :
    twMul Q (e R n a) (e R n a + e R n b) = (2 : R) • probeVec Q a b := by
  rw [twMul_probe Q ha hb hab rfl, probeVec, smul_add, smul_neg, ← neg_smul, smul_smul]

omit [TrivialStar R] in
/-- The scalar reference coordinate of `probeVec Q a b` is `-1` whenever `Q` preserves pure
vectors and `a ≠ b`. -/
theorem dot_probeVec_one {Q : Tower R n →ₗ[R] Tower R n}
    (hQ : ∀ v, re n v = 0 → re n (Q v) = 0) {a b : BitVec n} (hab : a ≠ b) :
    dot n (probeVec Q a b) 1 = -1 := by
  have hp : a ^^^ b ≠ 0#n := fun h => hab (BitVec.xor_eq_zero_iff.1 h)
  have hre : re n (e R n (a ^^^ b)) = 0 := by rw [re_e, ite_eq_right hp]
  rw [probeVec, dot_add_left, dot_neg_left, dot_one_right, re_one, dot_smul_left, dot_one_right,
    hQ _ hre, mul_zero, add_zero]

omit [TrivialStar R] in
/-- The coordinate of `probeVec Q a b` along a pure basis unit `e l` (`l ≠ 0#n`) is
`sign n a b * Q[l, a ^^^ b]`. -/
theorem dot_probeVec_e (Q : Tower R n →ₗ[R] Tower R n) {a b l : BitVec n} (hl : l ≠ 0#n) :
    dot n (probeVec Q a b) (e R n l) =
      (sign n a b : R) * dot n (Q (e R n (a ^^^ b))) (e R n l) := by
  rw [probeVec, dot_add_left, dot_neg_left, dot_one_left, re_e, ite_eq_right hl, neg_zero,
    zero_add, dot_smul_left]

/-- Unnormalized scalar projection weight `⟨w, e_0⟩^2`. -/
def phaseProjZero (w : Tower R n) : R :=
  dot n w 1 ^ 2

/-- Twice the unnormalized plus-branch projection weight `⟨w, e_0 + e_l⟩^2`. -/
def twoProjPlus (w : Tower R n) (l : BitVec n) : R :=
  (dot n w 1 + dot n w (e R n l)) ^ 2

/-- Twice the unnormalized minus-branch projection weight `⟨w, e_0 - e_l⟩^2`. -/
def twoProjMinus (w : Tower R n) (l : BitVec n) : R :=
  (dot n w 1 - dot n w (e R n l)) ^ 2

omit [TrivialStar R] in
/-- Division-free phase-referenced recovery identity over every commutative ring `R`:
`-(twoProjPlus w l - twoProjMinus w l) = 4 * σ * phaseProjZero w * Q[l, a ^^^ b]`. -/
theorem phaseReadout_unnormalized {Q : Tower R n →ₗ[R] Tower R n}
    (hQ : ∀ v, re n v = 0 → re n (Q v) = 0) {a b l : BitVec n} (hab : a ≠ b) (hl : l ≠ 0#n) :
    -(twoProjPlus (probeVec Q a b) l - twoProjMinus (probeVec Q a b) l) =
      4 * (sign n a b : R) * phaseProjZero (probeVec Q a b) *
        dot n (Q (e R n (a ^^^ b))) (e R n l) := by
  rw [twoProjPlus, twoProjMinus, phaseProjZero, dot_probeVec_one hQ hab, dot_probeVec_e Q hl]
  ring

omit [CommRing R] [StarRing R] [TrivialStar R] in
/-- The square of `sign n a b` is `1`. -/
theorem sign_mul_self (n : ℕ) (a b : BitVec n) : sign n a b * sign n a b = 1 := by
  rw [sign]
  split_ifs <;> norm_num

/-- Sign-diagonal twist mapping `1 ↦ 0` and each pure basis unit `e m` to `ε m • e m`. -/
def diagSignTwist (ε : BitVec n → R) : Tower R n →ₗ[R] Tower R n where
  toFun v := ∑ m : BitVec n, (if m = 0#n then 0 else dot n v (e R n m) * ε m) • e R n m
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = 0#n
    · simp only [ite_eq_left hm, zero_smul, add_zero]
    · simp only [ite_eq_right hm, dot_add_left, add_mul, add_smul]
  map_smul' r v := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = 0#n
    · simp only [ite_eq_left hm, zero_smul, smul_zero]
    · simp only [ite_eq_right hm, dot_smul_left, mul_assoc, smul_smul]

omit [TrivialStar R] in
theorem diagSignTwist_e (ε : BitVec n → R) (m : BitVec n) :
    diagSignTwist ε (e R n m) = if m = 0#n then 0 else ε m • e R n m := by
  change (∑ p : BitVec n,
    (if p = 0#n then 0 else dot n (e R n m) (e R n p) * ε p) • e R n p) = _
  rw [Finset.sum_eq_single m]
  · rw [dot_e_e, ite_eq_left rfl, one_mul]
    by_cases hm : m = 0#n
    · rw [ite_eq_left hm, ite_eq_left hm, zero_smul]
    · rw [ite_eq_right hm, ite_eq_right hm]
  · intro p _ hpm
    rw [dot_e_e, ite_eq_right (Ne.symm hpm), zero_mul, ite_self, zero_smul]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

omit [TrivialStar R] in
/-- Negating the diagonal negates the twist. -/
theorem diagSignTwist_neg (ε : BitVec n → R) :
    diagSignTwist (fun m => -ε m) = -diagSignTwist ε := by
  refine LinearMap.ext fun v => ?_
  change (∑ m : BitVec n, (if m = 0#n then 0 else dot n v (e R n m) * -ε m) • e R n m) =
    -(∑ m : BitVec n, (if m = 0#n then 0 else dot n v (e R n m) * ε m) • e R n m)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0#n
  · simp only [ite_eq_left hm, zero_smul, neg_zero]
  · simp only [ite_eq_right hm, mul_neg, neg_smul]

omit [TrivialStar R] in
/-- Every sign-diagonal twist maps every vector into the pure subspace. -/
theorem re_diagSignTwist_eq_zero (ε : BitVec n → R) (v : Tower R n) :
    re n (diagSignTwist ε v) = 0 := by
  rw [map_eq_sum_dot_e_smul (diagSignTwist ε) v]
  refine Finset.sum_induction _ (fun w => re n w = 0)
    (fun a b ha hb => by rw [re_add, ha, hb, add_zero]) (re_zero n) fun m _ => ?_
  rw [re_smul, diagSignTwist_e]
  by_cases hm : m = 0#n
  · rw [ite_eq_left hm, re_zero, mul_zero]
  · rw [ite_eq_right hm, re_smul, re_e, ite_eq_right hm, mul_zero, mul_zero]

omit [TrivialStar R] in
/-- Coordinatewise squared norm of `twMul (diagSignTwist ε) (e u) (e m)` for a pure unit `e u`
when `ε m ^ 2 = 1` on every pure index: every basis pair contributes `4`, independent of `ε`. -/
theorem dot_twMul_diagSignTwist_e_self {ε : BitVec n → R}
    (hε : ∀ m, m ≠ 0#n → ε m ^ 2 = 1) {u : BitVec n} (hu : u ≠ 0#n) (m : BitVec n) :
    dot n (twMul (diagSignTwist ε) (e R n u) (e R n m))
      (twMul (diagSignTwist ε) (e R n u) (e R n m)) = 4 := by
  by_cases hm : m = 0#n
  · subst hm
    rw [e_zero, twMul_one_right, dot_smul_left, dot_smul_right, dot_e_e, ite_eq_left rfl]
    ring
  · by_cases hum : u = m
    · subst hum
      rw [twMul_self, e_mul_self n hu, dot_smul_left, dot_smul_right, dot_neg_left, dot_neg_right,
        neg_neg, dot_one_right, re_one]
      ring
    · have hxor : u ^^^ m ≠ 0#n := fun h => hum (BitVec.xor_eq_zero_iff.1 h)
      rw [twMul_of_mul_comm_neg _ (e_mul_e_anticomm n hu hm hum), e_mul_e_sign,
        ← Int.cast_smul_eq_zsmul R, map_smul, diagSignTwist_e, ite_eq_right hxor, smul_smul,
        smul_smul, dot_smul_left, dot_smul_right, dot_e_e, ite_eq_left rfl]
      have hs : ((sign n u m : R) ^ 2) = 1 := by
        rw [sq, ← Int.cast_mul, sign_mul_self, Int.cast_one]
      have he : ε (u ^^^ m) ^ 2 = 1 := hε (u ^^^ m) hxor
      calc (2 * (sign n u m : R) * ε (u ^^^ m)) *
            (2 * (sign n u m : R) * ε (u ^^^ m) * 1)
          = 4 * ((sign n u m : R) ^ 2) * (ε (u ^^^ m) ^ 2) := by ring
        _ = 4 := by rw [hs, he]; ring

omit [TrivialStar R] in
/-- For every sign-diagonal involution (`ε m ^ 2 = 1` on pure indices), the Gram trace
`∑ m, dot n (twMul Q (e u) (e m)) (twMul Q (e u) (e m))` equals `4 * 2 ^ n` on every pure unit
`e u`, independent of the signs `ε`. For the halved twisted product `x <>_Q y` this is
`h_Q(e u) = 2 ^ n`. -/
theorem twMul_unitGram_diagSignTwist {ε : BitVec n → R}
    (hε : ∀ m, m ≠ 0#n → ε m ^ 2 = 1) {u : BitVec n} (hu : u ≠ 0#n) :
    (∑ m : BitVec n, dot n (twMul (diagSignTwist ε) (e R n u) (e R n m))
      (twMul (diagSignTwist ε) (e R n u) (e R n m))) = 4 * (2 : R) ^ n := by
  have hterm : ∀ m : BitVec n,
      dot n (twMul (diagSignTwist ε) (e R n u) (e R n m))
        (twMul (diagSignTwist ε) (e R n u) (e R n m)) = 4 :=
    dot_twMul_diagSignTwist_e_self hε hu
  simp only [hterm, Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

/-- The identity map agrees with `diagSignTwist (fun _ => 1)` on every pure vector, hence gives
the same `twMul` on every pair of inputs. -/
theorem twMul_id_eq_diagSignTwist_one (x y : Tower R n) :
    twMul (LinearMap.id : Tower R n →ₗ[R] Tower R n) x y =
      twMul (diagSignTwist (fun _ : BitVec n => (1 : R))) x y := by
  have hc : re n (x * y - y * x) = 0 := by rw [re_sub, re_mul_comm, sub_self]
  have hQ : diagSignTwist (fun _ : BitVec n => (1 : R)) (x * y - y * x) = x * y - y * x := by
    conv_lhs => rw [map_eq_sum_dot_e_smul (diagSignTwist (fun _ => (1 : R))) (x * y - y * x)]
    conv_rhs => rw [← (basis R n).sum_repr (x * y - y * x)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [basis_apply, dot_e_right, diagSignTwist_e]
    by_cases hm : m = 0#n
    · subst hm
      have h0 : (basis R n).repr (x * y - y * x) 0#n = 0 := by
        rw [← dot_e_right, e_zero, dot_one_right, hc]
      rw [ite_eq_left rfl, h0, zero_smul, zero_smul]
    · rw [ite_eq_right hm, one_smul]
  rw [twMul, twMul, LinearMap.id_apply, hQ]

omit [TrivialStar R] in
/-- For every sign-diagonal involution (`ε m ^ 2 = 1` on pure indices), the squared coordinate
intensities `dot n (probeVec Q a b) (e i) ^ 2` are `1` at `0#n` and `a ^^^ b`, and `0` elsewhere,
independent of `ε`. -/
theorem dot_probeVec_diagSignTwist_sq {ε : BitVec n → R}
    (hε : ∀ m, m ≠ 0#n → ε m ^ 2 = 1) {a b : BitVec n} (hab : a ≠ b) (i : BitVec n) :
    dot n (probeVec (diagSignTwist ε) a b) (e R n i) ^ 2 =
      if i = 0#n ∨ i = a ^^^ b then 1 else 0 := by
  have hp : a ^^^ b ≠ 0#n := fun h => hab (BitVec.xor_eq_zero_iff.1 h)
  by_cases hi0 : i = 0#n
  · subst hi0
    rw [e_zero, dot_probeVec_one (fun v _ => re_diagSignTwist_eq_zero ε v) hab,
      ite_eq_left (Or.inl rfl)]
    ring
  · rw [dot_probeVec_e _ hi0, diagSignTwist_e, ite_eq_right hp, dot_smul_left, dot_e_e]
    by_cases hip : i = a ^^^ b
    · subst hip
      rw [ite_eq_left rfl, ite_eq_left (Or.inr rfl), mul_one, mul_pow]
      have hs : ((sign n a b : R) ^ 2) = 1 := by
        rw [sq, ← Int.cast_mul, sign_mul_self, Int.cast_one]
      rw [hs, hε (a ^^^ b) hp, one_mul]
    · have hne : a ^^^ b ≠ i := Ne.symm hip
      rw [ite_eq_right hne, ite_eq_right (not_or.2 ⟨hi0, hip⟩)]
      ring

omit [TrivialStar R] in
/-- Squared norm `dot n w w` of `probeVec (diagSignTwist ε) a b` equals `2` for every
sign-diagonal involution. -/
theorem dot_probeVec_diagSignTwist_self {ε : BitVec n → R}
    (hε : ∀ m, m ≠ 0#n → ε m ^ 2 = 1) {a b : BitVec n} (hab : a ≠ b) :
    dot n (probeVec (diagSignTwist ε) a b) (probeVec (diagSignTwist ε) a b) = 2 := by
  have hp : a ^^^ b ≠ 0#n := fun h => hab (BitVec.xor_eq_zero_iff.1 h)
  have hre : re n (e R n (a ^^^ b)) = 0 := by rw [re_e, ite_eq_right hp]
  rw [probeVec, diagSignTwist_e, ite_eq_right hp, smul_smul, dot_add_left, dot_add_right,
    dot_add_right, dot_neg_left, dot_neg_right, neg_neg, dot_one_right, re_one, dot_neg_left,
    dot_smul_right, dot_one_left, hre, mul_zero, neg_zero, dot_smul_left, dot_neg_right,
    dot_one_right, hre, neg_zero, mul_zero, dot_smul_left, dot_smul_right, dot_e_e,
    ite_eq_left rfl]
  have hs : ((sign n a b : R) ^ 2) = 1 := by
    rw [sq, ← Int.cast_mul, sign_mul_self, Int.cast_one]
  have he : ε (a ^^^ b) ^ 2 = 1 := hε (a ^^^ b) hp
  calc 1 + 0 + (0 + (sign n a b : R) * ε (a ^^^ b) * ((sign n a b : R) * ε (a ^^^ b) * 1))
      = 1 + ((sign n a b : R) ^ 2) * (ε (a ^^^ b) ^ 2) := by ring
    _ = 2 := by rw [hs, he]; ring

end Ring

section Field

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {n : ℕ}

/-- Normalized projection probability `p_0` of `w` onto `e 0`. -/
def probZero (w : Tower K n) : K :=
  dot n w 1 ^ 2 / dot n w w

/-- Normalized projection probability `p_+` of `w` onto `(e 0 + e l) / √2`. -/
def probPlus (w : Tower K n) (l : BitVec n) : K :=
  (dot n w 1 + dot n w (e K n l)) ^ 2 / (2 * dot n w w)

/-- Normalized projection probability `p_-` of `w` onto `(e 0 - e l) / √2`. -/
def probMinus (w : Tower K n) (l : BitVec n) : K :=
  (dot n w 1 - dot n w (e K n l)) ^ 2 / (2 * dot n w w)

/-- Normalized intensity `|w_i|^2 / |w|^2` of `w` on the basis unit `e i`. -/
def intensity (w : Tower K n) (i : BitVec n) : K :=
  dot n w (e K n i) ^ 2 / dot n w w

omit [TrivialStar K] in
/-- `probZero` is unchanged when `w` is scaled by a nonzero `c`. -/
theorem probZero_smul {c : K} (hc : c ≠ 0) (w : Tower K n) : probZero (c • w) = probZero w := by
  have h : c * (c * dot n w w) = c ^ 2 * dot n w w := by ring
  rw [probZero, probZero, dot_smul_left, dot_smul_left, dot_smul_right, h, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

omit [TrivialStar K] in
/-- `probPlus` is unchanged when `w` is scaled by a nonzero `c`. -/
theorem probPlus_smul {c : K} (hc : c ≠ 0) (w : Tower K n) (l : BitVec n) :
    probPlus (c • w) l = probPlus w l := by
  have h : 2 * (c * (c * dot n w w)) = c ^ 2 * (2 * dot n w w) := by ring
  rw [probPlus, probPlus, dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_right, h,
    ← mul_add, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

omit [TrivialStar K] in
/-- `probMinus` is unchanged when `w` is scaled by a nonzero `c`. -/
theorem probMinus_smul {c : K} (hc : c ≠ 0) (w : Tower K n) (l : BitVec n) :
    probMinus (c • w) l = probMinus w l := by
  have h : 2 * (c * (c * dot n w w)) = c ^ 2 * (2 * dot n w w) := by ring
  rw [probMinus, probMinus, dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_right, h,
    ← mul_sub, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

omit [TrivialStar K] in
/-- `intensity` is unchanged when `w` is scaled by a nonzero `c`. -/
theorem intensity_smul {c : K} (hc : c ≠ 0) (w : Tower K n) (i : BitVec n) :
    intensity (c • w) i = intensity w i := by
  have h : c * (c * dot n w w) = c ^ 2 * dot n w w := by ring
  rw [intensity, intensity, dot_smul_left, dot_smul_left, dot_smul_right, h, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

omit [TrivialStar K] in
/-- Normalized phase-referenced readout recovers `Q[l, a ^^^ b]` directly from `p_0`, `p_+`, `p_-`,
canceling the common normalization `dot n w w` (`scripts/a5_twist_phase_reference.py`, `A5-755`). -/
theorem phaseReadout_prob_eq (h2 : (2 : K) ≠ 0) {Q : Tower K n →ₗ[K] Tower K n}
    (hQ : ∀ v, re n v = 0 → re n (Q v) = 0) {a b l : BitVec n} (hab : a ≠ b) (hl : l ≠ 0#n)
    (hnorm : dot n (probeVec Q a b) (probeVec Q a b) ≠ 0) :
    -(probPlus (probeVec Q a b) l - probMinus (probeVec Q a b) l) /
        (2 * (sign n a b : K) * probZero (probeVec Q a b)) =
      dot n (Q (e K n (a ^^^ b))) (e K n l) := by
  have hs : (sign n a b : K) ≠ 0 := by
    intro h0
    have hsq : ((sign n a b : K) ^ 2) = 1 := by
      rw [sq, ← Int.cast_mul, sign_mul_self, Int.cast_one]
    rw [h0, zero_pow (by norm_num)] at hsq
    exact zero_ne_one hsq
  rw [probPlus, probMinus, probZero, dot_probeVec_one hQ hab, dot_probeVec_e Q hl]
  field_simp [h2, hs, hnorm]
  ring

omit [TrivialStar K] in
/-- The readout on the twisted product itself: where `2 ≠ 0` and the halved product has nonzero
norm, the probabilities of `twMul Q (e a) (e a + e b)`, for distinct pure `a` and `b`, recover
`Q[l, a ^^^ b]` at every pure `l`. -/
theorem phaseReadout_twMul_eq (h2 : (2 : K) ≠ 0) {Q : Tower K n →ₗ[K] Tower K n}
    (hQ : ∀ v, re n v = 0 → re n (Q v) = 0) {a b l : BitVec n} (ha : a ≠ 0#n) (hb : b ≠ 0#n)
    (hab : a ≠ b) (hl : l ≠ 0#n) (hnorm : dot n (probeVec Q a b) (probeVec Q a b) ≠ 0) :
    -(probPlus (twMul Q (e K n a) (e K n a + e K n b)) l -
        probMinus (twMul Q (e K n a) (e K n a + e K n b)) l) /
        (2 * (sign n a b : K) * probZero (twMul Q (e K n a) (e K n a + e K n b))) =
      dot n (Q (e K n (a ^^^ b))) (e K n l) := by
  rw [twMul_probe_eq_two_smul Q ha hb hab, probPlus_smul h2, probMinus_smul h2, probZero_smul h2]
  exact phaseReadout_prob_eq h2 hQ hab hl hnorm

/-- The indefinite involution `qind` of `A_5` (`scripts/a5_twist_moments.py`): `-1` on `e_10` and
`+1` on the remaining 30 pure basis units. -/
def qindTwist (K : Type u) [Field K] [StarRing K] :
    Tower K 5 →ₗ[K] Tower K 5 :=
  diagSignTwist fun m : BitVec 5 => if m = 10#5 then (-1 : K) else 1

/-- The identity twist on the pure subspace of `A_5`. -/
def idPureTwist (K : Type u) [Field K] [StarRing K] :
    Tower K 5 →ₗ[K] Tower K 5 :=
  diagSignTwist fun _ : BitVec 5 => (1 : K)

/-- The negated identity twist `-I` on the pure subspace of `A_5` (`scalar:-1` of
`scripts/a5_twist_moments.py`). -/
def negIdPureTwist (K : Type u) [Field K] [StarRing K] :
    Tower K 5 →ₗ[K] Tower K 5 :=
  diagSignTwist fun _ : BitVec 5 => (-1 : K)

/-- The diagonal perturbation `q1` of `scripts/a5_twist_moments.py`: `7/5` on `e_2`, `1/5` on
`e_3`, and `1` on the remaining 29 pure basis units of `A_5`. -/
def q1Twist (K : Type u) [Field K] [StarRing K] :
    Tower K 5 →ₗ[K] Tower K 5 :=
  diagSignTwist fun m : BitVec 5 =>
    if m = 2#5 then (7 : K) / 5 else if m = 3#5 then (1 : K) / 5 else 1

/-- The symmetric off-diagonal twist `q3` of `scripts/a5_twist_moments.py`:
`I + (1/5)(E_{2,3} + E_{3,2})` on the pure subspace of `A_5`. -/
def q3Twist (K : Type u) [Field K] [StarRing K] :
    Tower K 5 →ₗ[K] Tower K 5 where
  toFun v :=
    idPureTwist K v +
      ((1 : K) / 5 * dot 5 v (e K 5 2#5)) • e K 5 3#5 +
      ((1 : K) / 5 * dot 5 v (e K 5 3#5)) • e K 5 2#5
  map_add' x y := by
    simp only [map_add, dot_add_left, mul_add, add_smul]
    abel
  map_smul' r x := by
    simp only [map_smul, dot_smul_left, RingHom.id_apply, smul_add, smul_smul]
    congr 1
    · congr 1
      congr 1
      ring
    · congr 1
      ring

omit [TrivialStar K] in
theorem re_q3Twist_eq_zero (v : Tower K 5) : re 5 (q3Twist K v) = 0 := by
  have h2 : (2#5 : BitVec 5) ≠ 0#5 := by decide
  have h3 : (3#5 : BitVec 5) ≠ 0#5 := by decide
  change re 5 (idPureTwist K v + ((1 : K) / 5 * dot 5 v (e K 5 2#5)) • e K 5 3#5 +
      ((1 : K) / 5 * dot 5 v (e K 5 3#5)) • e K 5 2#5) = 0
  rw [re_add, re_add, idPureTwist, re_diagSignTwist_eq_zero, re_smul, re_smul, re_e, re_e,
    ite_eq_right h3, ite_eq_right h2, mul_zero, mul_zero, add_zero, add_zero]

private theorem dot_self_nonneg_rat : ∀ {n : ℕ} (x : Tower ℚ n), (0 : ℚ) ≤ dot n x x
  | 0, x => mul_self_nonneg (show ℚ from x)
  | _ + 1, ⟨a, b⟩ => add_nonneg (dot_self_nonneg_rat a) (dot_self_nonneg_rat b)

private theorem re_sq_le_dot_self_rat : ∀ {n : ℕ} (x : Tower ℚ n), re n x ^ 2 ≤ dot n x x
  | 0, x => by
    change (show ℚ from x) ^ 2 ≤ (show ℚ from x) * (show ℚ from x)
    rw [sq]
  | n + 1, ⟨a, b⟩ => by
    change re n a ^ 2 ≤ dot n a a + dot n b b
    have ha := re_sq_le_dot_self_rat a
    have hb := dot_self_nonneg_rat b
    linarith

private theorem dot_probeVec_self_ne_zero_rat {n : ℕ} {Q : Tower ℚ n →ₗ[ℚ] Tower ℚ n}
    (hQ : ∀ v, re n v = 0 → re n (Q v) = 0) {a b : BitVec n} (hab : a ≠ b) :
    dot n (probeVec Q a b) (probeVec Q a b) ≠ 0 := by
  have hre : re n (probeVec Q a b) = -1 := by
    rw [← dot_one_right, dot_probeVec_one hQ hab]
  have hge : (1 : ℚ) ≤ dot n (probeVec Q a b) (probeVec Q a b) := by
    have h := re_sq_le_dot_self_rat (probeVec Q a b)
    rw [hre] at h
    norm_num at h
    exact h
  linarith

/-- Unconditional rational phase-referenced readout at every level `n`: because
`re n (probeVec Q a b) = -1` implies `dot n w w ≥ 1 > 0`, every pure-preserving rational linear
twist `Q` is recovered entrywise without a separate nonvanishing-norm hypothesis (`A5-755`). -/
theorem phaseReadout_prob_eq_rat {n : ℕ} {Q : Tower ℚ n →ₗ[ℚ] Tower ℚ n}
    (hQ : ∀ v, re n v = 0 → re n (Q v) = 0) {a b l : BitVec n} (hab : a ≠ b) (hl : l ≠ 0#n) :
    -(probPlus (probeVec Q a b) l - probMinus (probeVec Q a b) l) /
        (2 * (sign n a b : ℚ) * probZero (probeVec Q a b)) =
      dot n (Q (e ℚ n (a ^^^ b))) (e ℚ n l) := by
  exact phaseReadout_prob_eq (by norm_num) hQ hab hl (dot_probeVec_self_ne_zero_rat hQ hab)

/-- At every level `n ≥ 2` each column `p ≠ 0` of a pure-preserving rational twist `Q` has a probe
pair whose twisted product returns every entry `Q[l, p]` through the three probabilities. -/
theorem exists_probe_phaseReadout_rat {n : ℕ} (hn : 2 ≤ n) {Q : Tower ℚ n →ₗ[ℚ] Tower ℚ n}
    (hQ : ∀ v, re n v = 0 → re n (Q v) = 0) {p : BitVec n} (hp : p ≠ 0#n) :
    ∃ a b : BitVec n, a ≠ 0#n ∧ b ≠ 0#n ∧ a ≠ b ∧ a ^^^ b = p ∧ ∀ l : BitVec n, l ≠ 0#n →
      -(probPlus (twMul Q (e ℚ n a) (e ℚ n a + e ℚ n b)) l -
          probMinus (twMul Q (e ℚ n a) (e ℚ n a + e ℚ n b)) l) /
          (2 * (sign n a b : ℚ) * probZero (twMul Q (e ℚ n a) (e ℚ n a + e ℚ n b))) =
        dot n (Q (e ℚ n p)) (e ℚ n l) := by
  obtain ⟨a, b, ha, hb, hab, hxor⟩ := exists_probe_pair hn hp
  refine ⟨a, b, ha, hb, hab, hxor, fun l hl => ?_⟩
  rw [phaseReadout_twMul_eq (by norm_num) hQ ha hb hab hl
    (dot_probeVec_self_ne_zero_rat hQ hab), hxor]

/-- `A5-755` R1 (`I` arm): exact recovery of all 961 pure entries `(l, a ^^^ b)` of
`idPureTwist ℚ`. -/
theorem idPureTwist_phaseReadout {a b l : BitVec 5} (hab : a ≠ b) (hl : l ≠ 0#5) :
    -(probPlus (probeVec (idPureTwist ℚ) a b) l - probMinus (probeVec (idPureTwist ℚ) a b) l) /
        (2 * (sign 5 a b : ℚ) * probZero (probeVec (idPureTwist ℚ) a b)) =
      dot 5 (idPureTwist ℚ (e ℚ 5 (a ^^^ b))) (e ℚ 5 l) :=
  phaseReadout_prob_eq_rat (fun v _ => re_diagSignTwist_eq_zero _ v) hab hl

/-- `A5-755` R1 (`-I` arm): exact recovery of all 961 pure entries of `negIdPureTwist ℚ`. -/
theorem negIdPureTwist_phaseReadout {a b l : BitVec 5} (hab : a ≠ b) (hl : l ≠ 0#5) :
    -(probPlus (probeVec (negIdPureTwist ℚ) a b) l -
        probMinus (probeVec (negIdPureTwist ℚ) a b) l) /
        (2 * (sign 5 a b : ℚ) * probZero (probeVec (negIdPureTwist ℚ) a b)) =
      dot 5 (negIdPureTwist ℚ (e ℚ 5 (a ^^^ b))) (e ℚ 5 l) :=
  phaseReadout_prob_eq_rat (fun v _ => re_diagSignTwist_eq_zero _ v) hab hl

/-- `A5-755` R5 (labeled basis sign): `negIdPureTwist ℚ` reads `-1` on every pure diagonal
entry `(a ^^^ b, a ^^^ b)` in the labeled basis, separating `-I` from `I`. -/
theorem negIdPureTwist_phaseReadout_diag {a b : BitVec 5} (hab : a ≠ b) :
    -(probPlus (probeVec (negIdPureTwist ℚ) a b) (a ^^^ b) -
        probMinus (probeVec (negIdPureTwist ℚ) a b) (a ^^^ b)) /
        (2 * (sign 5 a b : ℚ) * probZero (probeVec (negIdPureTwist ℚ) a b)) = -1 := by
  have hp : a ^^^ b ≠ 0#5 := fun h => hab (BitVec.xor_eq_zero_iff.1 h)
  rw [negIdPureTwist_phaseReadout hab hp, negIdPureTwist, diagSignTwist_e, ite_eq_right hp,
    dot_smul_left, dot_e_e, ite_eq_left rfl, mul_one]

/-- `A5-755` R1 (`q1` arm): exact recovery of all 961 pure entries of `q1Twist ℚ`. -/
theorem q1Twist_phaseReadout {a b l : BitVec 5} (hab : a ≠ b) (hl : l ≠ 0#5) :
    -(probPlus (probeVec (q1Twist ℚ) a b) l - probMinus (probeVec (q1Twist ℚ) a b) l) /
        (2 * (sign 5 a b : ℚ) * probZero (probeVec (q1Twist ℚ) a b)) =
      dot 5 (q1Twist ℚ (e ℚ 5 (a ^^^ b))) (e ℚ 5 l) :=
  phaseReadout_prob_eq_rat (fun v _ => re_diagSignTwist_eq_zero _ v) hab hl

/-- `A5-755` R1 (`q3` arm): exact recovery of all 961 pure entries of `q3Twist ℚ`. -/
theorem q3Twist_phaseReadout {a b l : BitVec 5} (hab : a ≠ b) (hl : l ≠ 0#5) :
    -(probPlus (probeVec (q3Twist ℚ) a b) l - probMinus (probeVec (q3Twist ℚ) a b) l) /
        (2 * (sign 5 a b : ℚ) * probZero (probeVec (q3Twist ℚ) a b)) =
      dot 5 (q3Twist ℚ (e ℚ 5 (a ^^^ b))) (e ℚ 5 l) :=
  phaseReadout_prob_eq_rat (fun v _ => re_q3Twist_eq_zero v) hab hl

/-- `A5-755` R1 (`qind` arm): exact recovery of all 961 pure entries of `qindTwist ℚ`. -/
theorem qindTwist_phaseReadout {a b l : BitVec 5} (hab : a ≠ b) (hl : l ≠ 0#5) :
    -(probPlus (probeVec (qindTwist ℚ) a b) l - probMinus (probeVec (qindTwist ℚ) a b) l) /
        (2 * (sign 5 a b : ℚ) * probZero (probeVec (qindTwist ℚ) a b)) =
      dot 5 (qindTwist ℚ (e ℚ 5 (a ^^^ b))) (e ℚ 5 l) :=
  phaseReadout_prob_eq_rat (fun v _ => re_diagSignTwist_eq_zero _ v) hab hl

omit [StarRing K] [TrivialStar K] in
private theorem qind_sq_eq_one (m : BitVec 5) :
    ((if m = 10#5 then (-1 : K) else 1) ^ 2) = 1 := by
  split_ifs <;> ring

/-- `A5-755` R2 (Gram blindness): `I` and `qind` have identical Gram traces on all 31 pure units
of `A_5`. -/
theorem qindTwist_unitGram_eq_id {u : BitVec 5} (hu : u ≠ 0#5) :
    (∑ m : BitVec 5, dot 5 (twMul (qindTwist K) (e K 5 u) (e K 5 m))
      (twMul (qindTwist K) (e K 5 u) (e K 5 m))) =
    (∑ m : BitVec 5, dot 5 (twMul (LinearMap.id : Tower K 5 →ₗ[K] Tower K 5) (e K 5 u) (e K 5 m))
      (twMul (LinearMap.id : Tower K 5 →ₗ[K] Tower K 5) (e K 5 u) (e K 5 m))) := by
  have h1 := twMul_unitGram_diagSignTwist (R := K) (n := 5) (fun m _ => qind_sq_eq_one m) hu
  have h2 := twMul_unitGram_diagSignTwist (R := K) (n := 5) (ε := fun _ => (1 : K))
    (fun _ _ => by ring) hu
  have h3 : (∑ m : BitVec 5, dot 5 (twMul (LinearMap.id : Tower K 5 →ₗ[K] Tower K 5)
        (e K 5 u) (e K 5 m))
      (twMul (LinearMap.id : Tower K 5 →ₗ[K] Tower K 5) (e K 5 u) (e K 5 m))) =
      (∑ m : BitVec 5, dot 5 (twMul (idPureTwist K) (e K 5 u) (e K 5 m))
        (twMul (idPureTwist K) (e K 5 u) (e K 5 m))) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [idPureTwist, twMul_id_eq_diagSignTwist_one]
  rw [qindTwist, h1, h3, idPureTwist, h2]

omit [TrivialStar K] in
/-- `A5-755` R2/R3 (intensity blindness): on the probe pair `(1#5, 11#5)` for column `10#5`,
`I` and `qind` have identical squared coordinates on all 32 basis indices. -/
theorem qindTwist_probe_intensities_eq_id (i : BitVec 5) :
    dot 5 (probeVec (qindTwist K) 1#5 11#5) (e K 5 i) ^ 2 =
      dot 5 (probeVec (idPureTwist K) 1#5 11#5) (e K 5 i) ^ 2 := by
  have hab : (1#5 : BitVec 5) ≠ 11#5 := by decide
  rw [qindTwist, idPureTwist,
    dot_probeVec_diagSignTwist_sq (fun m _ => qind_sq_eq_one m) hab i,
    dot_probeVec_diagSignTwist_sq (fun _ _ => by ring) hab i]

/-- `A5-755` R2/R3 on the twisted product: for column `10#5` and the probe pair `(1#5, 11#5)`,
the product twisted by `qind` and twice the ordinary product (`Q = id`) have equal normalized
intensities on all 32 basis indices, where `2 ≠ 0`. -/
theorem qindTwist_twMul_intensity_eq_id (h2 : (2 : K) ≠ 0) (i : BitVec 5) :
    intensity (twMul (qindTwist K) (e K 5 1#5) (e K 5 1#5 + e K 5 11#5)) i =
      intensity (twMul (LinearMap.id : Tower K 5 →ₗ[K] Tower K 5)
        (e K 5 1#5) (e K 5 1#5 + e K 5 11#5)) i := by
  have h1 : (1#5 : BitVec 5) ≠ 0#5 := by decide
  have h11 : (11#5 : BitVec 5) ≠ 0#5 := by decide
  have hab : (1#5 : BitVec 5) ≠ 11#5 := by decide
  have hid : twMul (LinearMap.id : Tower K 5 →ₗ[K] Tower K 5) (e K 5 1#5)
      (e K 5 1#5 + e K 5 11#5) = (2 : K) • probeVec (idPureTwist K) 1#5 11#5 := by
    rw [twMul_id_eq_diagSignTwist_one]
    exact twMul_probe_eq_two_smul _ h1 h11 hab
  have hnq : dot 5 (probeVec (qindTwist K) 1#5 11#5) (probeVec (qindTwist K) 1#5 11#5) = 2 :=
    dot_probeVec_diagSignTwist_self (fun m _ => qind_sq_eq_one m) hab
  have hni : dot 5 (probeVec (idPureTwist K) 1#5 11#5) (probeVec (idPureTwist K) 1#5 11#5) = 2 :=
    dot_probeVec_diagSignTwist_self (fun _ _ => by ring) hab
  rw [hid, twMul_probe_eq_two_smul _ h1 h11 hab, intensity_smul h2, intensity_smul h2,
    intensity, intensity, hnq, hni, qindTwist_probe_intensities_eq_id]

/-- `A5-755` R5: conjugation is an isomorphism from the product twisted by `I` onto the product
twisted by `-I`, so the sign that the readout returns belongs to the labeled basis. -/
theorem star_twMul_idPureTwist (x y : Tower K 5) :
    star (twMul (idPureTwist K) x y) = twMul (negIdPureTwist K) (star x) (star y) := by
  have h := star_twMul (Q := idPureTwist K) (fun v _ => re_diagSignTwist_eq_zero _ v) x y
  have hn : negIdPureTwist K = -idPureTwist K := diagSignTwist_neg fun _ : BitVec 5 => (1 : K)
  rw [h, hn]

omit [TrivialStar K] in
/-- `A5-755` R2 (contrast separation, `I` arm): on `(1#5, 11#5)` at row `10#5`, the identity twist
has contrast `probPlus - probMinus = -1` and recovered entry `+1`. -/
theorem idTwist_phaseReadout_eq_one (h2 : (2 : K) ≠ 0) :
    probPlus (probeVec (idPureTwist K) 1#5 11#5) 10#5 -
        probMinus (probeVec (idPureTwist K) 1#5 11#5) 10#5 = -1 ∧
    -(probPlus (probeVec (idPureTwist K) 1#5 11#5) 10#5 -
        probMinus (probeVec (idPureTwist K) 1#5 11#5) 10#5) /
        (2 * (sign 5 1#5 11#5 : K) * probZero (probeVec (idPureTwist K) 1#5 11#5)) = 1 := by
  have hab : (1#5 : BitVec 5) ≠ 11#5 := by decide
  have hl : (10#5 : BitVec 5) ≠ 0#5 := by decide
  have hxor : (1#5 : BitVec 5) ^^^ 11#5 = 10#5 := by decide
  have hsig : sign 5 1#5 11#5 = 1 := by decide
  have hnorm : dot 5 (probeVec (idPureTwist K) 1#5 11#5) (probeVec (idPureTwist K) 1#5 11#5) = 2 :=
    dot_probeVec_diagSignTwist_self (fun _ _ => by ring) hab
  have hQ : ∀ v, re 5 v = 0 → re 5 (idPureTwist K v) = 0 := fun v _ =>
    re_diagSignTwist_eq_zero _ v
  have hread := phaseReadout_prob_eq h2 hQ hab hl (by rw [hnorm]; exact h2)
  rw [hxor, idPureTwist, diagSignTwist_e, ite_eq_right hl, one_smul, dot_e_e,
    ite_eq_left rfl] at hread
  refine ⟨?_, hread⟩
  rw [probPlus, probMinus, hnorm, dot_probeVec_one hQ hab, dot_probeVec_e _ hl, hxor, hsig,
    idPureTwist, diagSignTwist_e, ite_eq_right hl, one_smul, dot_e_e, ite_eq_left rfl]
  field_simp [h2]
  ring

omit [TrivialStar K] in
/-- `A5-755` R2 (contrast separation, `qind` arm): on `(1#5, 11#5)` at row `10#5`, `qind` has
opposite contrast `probPlus - probMinus = +1` and recovered entry `-1`. -/
theorem qindTwist_phaseReadout_eq_neg_one (h2 : (2 : K) ≠ 0) :
    probPlus (probeVec (qindTwist K) 1#5 11#5) 10#5 -
        probMinus (probeVec (qindTwist K) 1#5 11#5) 10#5 = 1 ∧
    -(probPlus (probeVec (qindTwist K) 1#5 11#5) 10#5 -
        probMinus (probeVec (qindTwist K) 1#5 11#5) 10#5) /
        (2 * (sign 5 1#5 11#5 : K) * probZero (probeVec (qindTwist K) 1#5 11#5)) = -1 := by
  have hab : (1#5 : BitVec 5) ≠ 11#5 := by decide
  have hl : (10#5 : BitVec 5) ≠ 0#5 := by decide
  have hxor : (1#5 : BitVec 5) ^^^ 11#5 = 10#5 := by decide
  have hsig : sign 5 1#5 11#5 = 1 := by decide
  have hnorm : dot 5 (probeVec (qindTwist K) 1#5 11#5) (probeVec (qindTwist K) 1#5 11#5) = 2 :=
    dot_probeVec_diagSignTwist_self (fun m _ => qind_sq_eq_one m) hab
  have hQ : ∀ v, re 5 v = 0 → re 5 (qindTwist K v) = 0 := fun v _ =>
    re_diagSignTwist_eq_zero _ v
  have hread := phaseReadout_prob_eq h2 hQ hab hl (by rw [hnorm]; exact h2)
  rw [hxor, qindTwist, diagSignTwist_e, ite_eq_right hl, ite_eq_left rfl, dot_smul_left, dot_e_e,
    ite_eq_left rfl, mul_one] at hread
  refine ⟨?_, hread⟩
  rw [probPlus, probMinus, hnorm, dot_probeVec_one hQ hab, dot_probeVec_e _ hl, hxor, hsig,
    qindTwist, diagSignTwist_e, ite_eq_right hl, ite_eq_left rfl, dot_smul_left, dot_e_e,
    ite_eq_left rfl]
  field_simp [h2]
  ring

end Field

end Tower

end CayleyDickson
