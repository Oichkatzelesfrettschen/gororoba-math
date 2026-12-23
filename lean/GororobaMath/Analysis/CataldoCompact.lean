/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoStatic

/-!
# Compact coordinates for the static threshold

The inverse map x = u/(1−u) and the factor 1−u preserve oriented
Wronskians. The midpoint u = 1/2 corresponds to x = 1.
-/

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
noncomputable section

def compactU (x : ℝ) := x / (1 + x)

def compactPotential (C u : ℂ) :=
  exteriorNumerator C (1-u) u / (576 * u^2 * (1-u)^2 * (4-u)^2)

def liftValue (v : ℝ → ℂ) (x : ℝ) := (1 + (x : ℂ)) * v (compactU x)

def liftSlope (v w : ℝ → ℂ) (x : ℝ) :=
  v (compactU x) + w (compactU x) / (1 + (x : ℂ))

theorem compact_potential (C : ℂ) {x : ℝ} (hx : 0 < x) :
    compactPotential C (compactU x) = (1 + (x : ℂ))^4 * radialPotential C 0 0 x := by
  have h : (1 + (x : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + x ≠ 0 by positivity)
  have p : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have q : 3 * (x : ℂ) + 4 ≠ 0 := by exact_mod_cast (show 3 * x + 4 ≠ 0 by positivity)
  have a : 1 - (compactU x : ℂ) = 1 / (1 + x) := by
    simp only [compactU, ofReal_div, ofReal_add, ofReal_one]
    field_simp
    ring
  have b : 4 - (compactU x : ℂ) = (3 * x + 4) / (1 + (x : ℂ)) := by
    simp only [compactU, ofReal_div, ofReal_add, ofReal_one]
    field_simp
    ring
  have n : exteriorNumerator C (1 - compactU x) (compactU x) =
      exteriorNumerator C 1 x / (1 + (x : ℂ))^4 := by
    rw [a]
    simp only [compactU, ofReal_div, ofReal_add, ofReal_one, exteriorNumerator]
    field_simp
  rw [compactPotential, n, a, b]
  simp only [compactU, ofReal_div, ofReal_add, ofReal_one, radialPotential, add_zero,
    zero_pow (by decide : 2 ≠ 0), zero_mul, show (x : ℂ) + 1 = 1 + x from add_comm _ _]
  field_simp

theorem compact_wronskian {x : ℝ} (hx : 0 < x) (v w g h : ℝ → ℂ) :
    liftValue v x * liftSlope g h x - liftSlope v w x * liftValue g x =
      v (compactU x) * h (compactU x) - w (compactU x) * g (compactU x) := by
  have ne : (1 + (x : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + x ≠ 0 by positivity)
  unfold liftValue liftSlope
  field_simp
  ring

theorem compact_lift {C : ℂ} {v w : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hv : HasDerivAt v (w (compactU x)) (compactU x))
    (hw : HasDerivAt w (compactPotential C (compactU x) * v (compactU x)) (compactU x)) :
    HasDerivAt (liftValue v) (liftSlope v w x) x ∧
      HasDerivAt (liftSlope v w) (radialPotential C 0 0 x * liftValue v x) x := by
  have ne : 1 + x ≠ 0 := by positivity
  have nc : 1 + (x : ℂ) ≠ 0 := by exact_mod_cast ne
  have a := hasDerivAt_id' x
  have z : HasDerivAt compactU (1 / (1+x)^2) x := by
    convert! a.div (a.const_add 1) ne using 1
    ring
  have d : HasDerivAt (fun y : ℝ => 1 + (y : ℂ)) 1 x := by
    simpa using a.ofReal_comp.const_add 1
  have i := hv.scomp x z
  have j := hw.scomp x z
  constructor
  · convert! d.mul i using 1
    simp only [liftSlope, Function.comp_apply, real_smul, ofReal_div, ofReal_one,
      ofReal_pow, ofReal_add]
    field_simp
  · convert! i.add (j.div d nc) using 1
    simp only [liftValue, Function.comp_apply, real_smul, ofReal_div, ofReal_one,
      ofReal_pow, ofReal_add,
      compact_potential _ hx]
    field_simp
    ring

private def splice (f g : ℝ → ℂ) (x : ℝ) := if x ≤ 1/2 then f x else g x

private theorem splice_jet {f g : ℝ → ℂ} {d : ℂ} (e : f (1 / 2) = g (1 / 2))
    (a : HasDerivAt f d (1 / 2)) (b : HasDerivAt g d (1 / 2)) :
    HasDerivAt (splice f g) d (1/2) := by
  have l : HasDerivWithinAt (splice f g) d (Iic (1/2)) (1/2) :=
    a.hasDerivWithinAt.congr (fun x h => ite_eq_left h) (ite_eq_left le_rfl)
  have r : HasDerivWithinAt (splice f g) d (Ici (1/2)) (1/2) := by
    apply b.hasDerivWithinAt.congr _ (by simp only [splice, ite_eq_left le_rfl, e])
    intro x hx
    rcases (show 1/2 ≤ x from hx).eq_or_lt with h|h
    · rw [← h]
      simp only [splice, ite_eq_left le_rfl, e]
    exact ite_eq_right (not_le.mpr h)
  exact (l.union r).hasDerivAt (by simp)

private theorem parallel_data {a b c d : ℂ} (nz : (c, d) ≠ (0, 0))
    (h : a * d - b * c = 0) : ∃ k : ℂ, a = k * c ∧ b = k * d := by
  by_cases hc : c = 0
  · have hd : d ≠ 0 := fun e => nz (Prod.ext hc e)
    rw [hc, mul_zero, sub_zero] at h
    exact ⟨b/d, by rw [hc, mul_zero]; exact (mul_eq_zero.mp h).resolve_right hd,
      (div_mul_cancel₀ b hd).symm⟩
  refine ⟨a/c, (div_mul_cancel₀ a hc).symm, ?_⟩
  field_simp
  linear_combination -h

def CompactEquation (C : ℂ) (v w : ℝ → ℂ) (u : ℝ) : Prop :=
  HasDerivAt v (w u) u ∧ HasDerivAt w (compactPotential C u * v u) u

private theorem join_equation {C : ℂ} {v w g h : ℝ → ℂ}
    (left : ∀ u ∈ Ioc (0 : ℝ) (1 / 2), CompactEquation C v w u)
    (right : ∀ u ∈ Ico (1 / 2 : ℝ) 1, CompactEquation C g h u)
    (e : v (1 / 2) = g (1 / 2)) (d : w (1 / 2) = h (1 / 2)) :
    ∀ u ∈ Ioo (0 : ℝ) 1, CompactEquation C (splice v g) (splice w h) u := by
  intro u hu
  rcases lt_trichotomy u (1/2) with l|rfl|r
  · obtain ⟨a, b⟩ := left u ⟨hu.1, l.le⟩
    have eq (V W : ℝ → ℂ) : splice V W =ᶠ[𝓝 u] V := by
      filter_upwards [gt_mem_nhds l] with x hx using ite_eq_left (le_of_lt hx)
    rw [CompactEquation, (eq w h).eq_of_nhds, (eq v g).eq_of_nhds]
    exact ⟨a.congr_of_eventuallyEq (eq _ _), b.congr_of_eventuallyEq (eq _ _)⟩
  · obtain ⟨a, b⟩ := left _ ⟨hu.1, le_rfl⟩
    obtain ⟨i, j⟩ := right _ ⟨le_rfl, hu.2⟩
    rw [CompactEquation, show splice v g (1/2) = v (1/2) from ite_eq_left le_rfl,
      show splice w h (1/2) = w (1/2) from ite_eq_left le_rfl]
    exact ⟨splice_jet e a (d ▸ i), splice_jet d b (e ▸ j)⟩
  · obtain ⟨a, b⟩ := right u ⟨r.le, hu.2⟩
    have eq (V W : ℝ → ℂ) : splice V W =ᶠ[𝓝 u] W := by
      filter_upwards [lt_mem_nhds r] with x hx using ite_eq_right (not_le.mpr hx)
    rw [CompactEquation, (eq w h).eq_of_nhds, (eq v g).eq_of_nhds]
    exact ⟨a.congr_of_eventuallyEq (eq _ _), b.congr_of_eventuallyEq (eq _ _)⟩

/-- The tail derivative h uses increasing u, including the sign from t = 1−u. -/
def CompactEnds (C : ℂ) (f : ℂ → ℂ) (v w g h : ℝ → ℂ) : Prop :=
  (∀ u ∈ Ioc (0 : ℝ) (1/2), CompactEquation C v w u) ∧
  (∀ u ∈ Ico (1/2 : ℝ) 1, CompactEquation C g h u) ∧
  (g (1/2), h (1/2)) ≠ (0, 0) ∧
  (∀ᶠ x : ℝ in 𝓝[>] 0, liftValue v x = f x ∧ liftSlope v w x = deriv f x) ∧
  Tendsto (liftValue g) atTop (𝓝 0) ∧ Tendsto (liftSlope g h) atTop (𝓝 0)

def compactMinor (v w g h : ℝ → ℂ) :=
  v (1/2) * h (1/2) - w (1/2) * g (1/2)

/-- Construct a global solution by matching Cauchy data at the midpoint.
The right column can have a zero value or a zero slope there. -/
theorem compact_neutral {C : ℂ} {f : ℂ → ℂ} {v w g h : ℝ → ℂ}
    (ends : CompactEnds C f v w g h) (zero : compactMinor v w g h = 0) :
    NeutralSolution C f := by
  obtain ⟨l, r, nz, base, tg, th⟩ := ends
  obtain ⟨k, e, d⟩ := parallel_data nz zero
  let G := fun x => k * g x
  let H := fun x => k * h x
  let V := splice v G
  let W := splice w H
  have right : ∀ u ∈ Ico (1/2 : ℝ) 1, CompactEquation C G H u := by
    intro u hu
    obtain ⟨a, b⟩ := r u hu
    refine ⟨a.const_mul k, ?_⟩
    unfold G
    rw [mul_left_comm]
    exact b.const_mul k
  have both := join_equation l right e d
  have far : ∀ᶠ x : ℝ in atTop, liftValue V x = k * liftValue g x ∧
      liftSlope V W x = k * liftSlope g h x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have big : ¬compactU x ≤ 1/2 := not_le.mpr ((lt_div_iff₀ (by linarith : 0 < 1+x)).2
      (by linarith))
    simp only [liftValue, liftSlope, V, W, splice, ite_eq_right big, G, H]
    constructor <;> ring
  refine ⟨liftValue V, liftSlope V W, ?_, ?_, ?_, ?_⟩
  · simpa using ((tg.const_mul k).congr' (far.mono fun _ h => h.1.symm))
  · simpa using ((th.const_mul k).congr' (far.mono fun _ h => h.2.symm))
  · intro x hx
    have hu : compactU x ∈ Ioo (0 : ℝ) 1 := by
      unfold compactU
      exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    exact compact_lift hx (both _ hu).1 (both _ hu).2
  · filter_upwards [base, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x a b c
    have pos : 0 < x := b
    have small : compactU x ≤ 1/2 :=
      (div_le_iff₀ (by positivity : 0 < 1+x)).2 (by linarith)
    simpa only [liftValue, liftSlope, V, W, splice, ite_eq_left small] using a

def thresholdLo : ℝ := 5629881613719 / 1717986918400
def thresholdHi : ℝ := 11259763227441 / 3435973836800

theorem threshold_window :
    327/100 ≤ thresholdLo ∧ thresholdLo < thresholdHi ∧ thresholdHi ≤ 105/32 := by
  norm_num [thresholdLo, thresholdHi]

/-- A continuous real minor with positive scaling suffices. Keeping the
scale outside the sign computation removes the irrational power of 1/2. -/
theorem compact_threshold {v w g h : ℝ → ℝ → ℂ} {f : ℝ → ℂ → ℂ} {M : ℝ → ℝ}
    (ends : ∀ C ∈ Icc thresholdLo thresholdHi, CompactEnds C (f C) (v C) (w C) (g C) (h C))
    (bind : ∀ C ∈ Icc thresholdLo thresholdHi, ∃ a : ℝ, 0 < a ∧
      compactMinor (v C) (w C) (g C) (h C) = a * (M C : ℂ))
    (cont : ContinuousOn M (Icc thresholdLo thresholdHi))
    (lo : M thresholdLo < 0) (hi : 0 < M thresholdHi) :
    ∃ C ∈ Ioo thresholdLo thresholdHi, NeutralSolution C (f C) := by
  obtain ⟨C, hc, z⟩ := intermediate_value_Icc threshold_window.2.1.le cont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨lo.le, hi.le⟩)
  obtain ⟨a, _, e⟩ := bind C hc
  refine ⟨C, ⟨hc.1.lt_of_ne ?_, hc.2.lt_of_ne ?_⟩, compact_neutral (ends C hc) ?_⟩
  · exact fun eq => lo.ne (eq.symm ▸ z)
  · exact fun eq => hi.ne (eq ▸ z.symm)
  rw [e, z, ofReal_zero, mul_zero]

/-- A pole pair at 1 and 1/r. For n > 0 the coefficient is affine in n
plus a second affine function times r^n. -/
def polePair (A B D E r t : ℂ) :=
  A / (1-t) + B / (1-t)^2 + D / (1-r*t) + E / (1-r*t)^2

def regularPart (C : ℂ) := C^2/64 - 11*C/24 + 4/9

theorem compact_left_poles {C t : ℂ} (ht : t ≠ 0) (h : 1 - t ≠ 0) (p : 4 - t ≠ 0) :
    t^2 * compactPotential C t = regularPart C +
      polePair (-(9*C^2 - 64*C + 3872)/288) (indicialBase C)
        ((13*C + 164)/36) (397/144) (1/4) t := by
  have w : 1 - 1/4*t = (4 - t)/4 := by ring
  unfold compactPotential regularPart polePair indicialBase exteriorNumerator
  rw [w]
  field_simp
  ring

theorem compact_right_poles {C t : ℂ} (ht : t ≠ 0) (h : 1 - t ≠ 0) (p : 3 + t ≠ 0) :
    t^2 * compactPotential C (1-t) = regularPart C +
      polePair ((6*C + 43)/96) (5/16) ((78*C + 587)/288) (397/144) (-1/3) t := by
  have w : 1 - -1/3*t = (3+t)/3 := by ring
  unfold compactPotential regularPart polePair exteriorNumerator
  rw [w, sub_sub_cancel, show 4 - (1-t) = 3+t by ring]
  field_simp
  ring

def poleCoefficient (A B D E r : ℝ) (n : ℕ) :=
  A + B * (n+1) + (D + E * (n+1)) * r^n

theorem pole_series {t : ℂ} (A B D E r : ℝ) (ht : ‖t‖ < 1) (hr : ‖(r : ℂ) * t‖ < 1) :
    HasSum (fun n : ℕ => (poleCoefficient A B D E r n : ℂ) * t^n)
      (polePair A B D E r t) := by
  have pair (a b z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun n : ℕ => (a + b * (n+1)) * z^n) (a/(1-z) + b/(1-z)^2) := by
    have e : 1-z ≠ 0 := sub_ne_zero.mpr (by intro q; rw [← q, norm_one] at hz; exact lt_irrefl _ hz)
    have s := hasSum_geometric_of_norm_lt_one hz
    have g := (s.mul_left a).add (((hasSum_coe_mul_geometric_of_norm_lt_one hz).add s).mul_left b)
    convert g using 1
    · ext n
      ring
    · field_simp
      ring
  rw [polePair, add_assoc (_ + _)]
  apply ((pair A B t ht).add (pair D E _ hr)).congr_fun
  intro n
  simp only [poleCoefficient, ofReal_add, ofReal_mul, ofReal_pow, ofReal_natCast,
    ofReal_one, mul_pow]
  ring

theorem pole_bound {A B D E r : ℝ} (hr : |r| ≤ 1)
    (hm : |A| + |B| + |D| + |E| ≤ 32) (n : ℕ) :
    |poleCoefficient A B D E r n| ≤ 32 * ((n : ℝ)+1) := by
  have b (a b : ℝ) : |a + b * ((n : ℝ)+1)| ≤ (|a| + |b|) * (n+1) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ)+1 by positivity)]
    nlinarith [mul_nonneg (abs_nonneg a) (Nat.cast_nonneg (α := ℝ) n)]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_pow]
  apply (add_le_add (b A B) ((mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) hr)).trans (b D E))).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

def leftP (C : ℝ) := poleCoefficient (-(9*C^2 - 64*C + 3872)/288)
  ((C^2 - 8*C + 384)/64) ((13*C + 164)/36) (397/144) (1/4)
def rightP (C : ℝ) := poleCoefficient ((6*C + 43)/96) (5/16)
  ((78*C + 587)/288) (397/144) (-1/3)

theorem compact_coefficients {C : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi) (n : ℕ) :
    |leftP C n| ≤ 32 * ((n : ℝ)+1) ∧ |rightP C n| ≤ 32 * ((n : ℝ)+1) := by
  have lo : 3 ≤ C := le_trans (by norm_num [thresholdLo]) hc.1
  have hi : C ≤ 4 := le_trans hc.2 (by norm_num [thresholdHi])
  have h : C^2 ≤ 16 := by nlinarith
  constructor
  · apply pole_bound (by norm_num) _ n
    rw [abs_of_neg (by nlinarith : -(9*C^2 - 64*C + 3872)/288 < 0),
      abs_of_pos (by nlinarith : 0 < (C^2 - 8*C + 384)/64),
      abs_of_pos (by linarith : 0 < (13*C + 164)/36)]
    norm_num
    linarith
  · apply pole_bound (by norm_num) _ n
    rw [abs_of_pos (by linarith : 0 < (6*C + 43)/96),
      abs_of_pos (by linarith : 0 < (78*C + 587)/288)]
    norm_num
    linarith

def CompactRecurrence (s : ℝ) (p a : ℕ → ℝ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ, 0 < n →
    n * ((n : ℝ) - 1 + 2*s) * a n =
      ∑ k ∈ Finset.range n, p (k+1) * a (n-1-k)

private theorem majorant (n : ℕ) :
    ∑ k ∈ Finset.range n, 32 * ((k : ℝ)+1) * (3/4 : ℝ)^k ≤ 512 := by
  have g := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)
  have d := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(3/4 : ℝ)‖ < 1)
  have sum : HasSum (fun k : ℕ => 32 * ((k : ℝ)+1) * (3/4 : ℝ)^k) 512 := by
    convert (d.add g).mul_left 32 using 1
    · ext k
      ring
    · norm_num
  exact (sum.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq sum.tsum_eq

/-- Twenty-four prefix bounds suffice at radius 3/4 for either exponent. -/
theorem compact_majorant {s K : ℝ} {p a : ℕ → ℝ} (hs : -1 / 4 ≤ s)
    (hp : ∀ k : ℕ, |p k| ≤ 32 * ((k : ℝ)+1)) (rec : CompactRecurrence s p a)
    (ini : ∀ n < 24, |a n| * (3/4 : ℝ)^n ≤ K) :
    ∀ n, |a n| * (3/4 : ℝ)^n ≤ K := by
  have hk : 0 ≤ K := le_trans (by positivity) (ini 0 (by decide))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 24
    · exact ini n hn
    have nn : (24 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
    have m : 512 ≤ n * ((n : ℝ) - 1 + 2*s) := by
      nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]
    have pos : 0 < n * ((n : ℝ) - 1 + 2*s) := by linarith
    apply le_of_mul_le_mul_left _ pos
    rw [← mul_assoc, ← abs_of_pos pos, ← abs_mul, rec.2 n (by omega), abs_of_pos pos]
    apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
    rw [Finset.sum_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right ((majorant (n+1)).trans m) hk)
    rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply Finset.sum_le_sum
    intro k h
    have hkn := Finset.mem_range.mp h
    calc
      _ = (|p (k+1)| * (3/4 : ℝ)^(k+1)) * (|a (n-1-k)| * (3/4 : ℝ)^(n-1-k)) := by
        rw [abs_mul, mul_mul_mul_comm (|p _|) _ (|a _|), ← pow_add,
          show k+1+(n-1-k) = n by omega]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hp _) (by positivity))
        (ih _ (by omega)) (by positivity) (by positivity)


def midpointValue (a : ℕ → ℝ) := ∑' n, a n * (1/2 : ℝ)^n
def midpointMoment (a : ℕ → ℝ) := ∑' n : ℕ, (n : ℝ) * (a n * (1/2 : ℝ)^n)

private theorem mid_bound {a : ℕ → ℝ} {K : ℝ}
    (h : ∀ n, |a n| * (3 / 4 : ℝ) ^ n ≤ K) (n : ℕ) :
    ‖a n * (1/2 : ℝ)^n‖ ≤ K * (2/3 : ℝ)^n := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^n)]
  nth_rw 1 [show (1/2 : ℝ) = 3/4 * (2/3) by norm_num]
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (by positivity)

private theorem moment_bound {a : ℕ → ℝ} {K : ℝ}
    (h : ∀ n, |a n| * (3 / 4 : ℝ) ^ n ≤ K) (n : ℕ) :
    ‖(n : ℝ) * (a n * (1/2 : ℝ)^n)‖ ≤ K * (n * (2/3 : ℝ)^n) := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)), mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (mid_bound h n) (by positivity)

private theorem geom : HasSum (fun n : ℕ => (2/3 : ℝ)^n) 3 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num) using 1
  norm_num

private theorem moment : HasSum (fun n : ℕ => (n : ℝ) * (2/3 : ℝ)^n) 6 := by
  convert hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(2/3 : ℝ)‖ < 1) using 1
  norm_num

theorem compact_remainder {a : ℕ → ℝ} {K : ℝ}
    (h : ∀ n, |a n| * (3 / 4 : ℝ) ^ n ≤ K) (m : ℕ) :
    |midpointValue a - ∑ n ∈ Finset.range m, a n * (1/2 : ℝ)^n| ≤
      K * (2/3 : ℝ)^m * 3 ∧
    |midpointMoment a - ∑ n ∈ Finset.range m, (n : ℝ) * (a n * (1/2 : ℝ)^n)| ≤
      K * (2/3 : ℝ)^m * (6 + m*3) := by
  have g := geom.mul_left K
  have j := moment.mul_left K
  have a₁ := g.summable.of_norm_bounded (mid_bound h)
  have a₂ := j.summable.of_norm_bounded (moment_bound h)
  constructor
  · rw [← Real.norm_eq_abs]
    apply ((hasSum_nat_add_iff' m).mpr a₁.hasSum).norm_le_of_bounded
      (geom.mul_left (K * (2/3 : ℝ)^m))
    intro n
    apply (mid_bound h _).trans_eq
    rw [pow_add]
    ring
  · rw [← Real.norm_eq_abs]
    apply ((hasSum_nat_add_iff' m).mpr a₂.hasSum).norm_le_of_bounded
      ((moment.add (geom.mul_left (m : ℝ))).mul_left (K * (2/3 : ℝ)^m))
    intro n
    apply (moment_bound h _).trans_eq
    rw [pow_add, Nat.cast_add]
    ring


/-- Discard the constant term of the potential after solving the indicial
equation. Only the positive-index coefficients enter the recursion. -/
def compactCoeff (s : ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : n = 0 then 1 else
    (∑ k ∈ (Finset.range n).attach, p (k.val+1) * compactCoeff s p (n-1-k.val)) /
      (n * ((n : ℝ)-1+2*s))
termination_by n
decreasing_by omega

theorem compact_unfold (s : ℝ) (p : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    compactCoeff s p n =
      (∑ k ∈ Finset.range n, p (k+1) * compactCoeff s p (n-1-k)) / (n * ((n : ℝ)-1+2*s)) := by
  rw [compactCoeff, dite_eq_right hn.ne', ← Finset.sum_attach (Finset.range n)]

theorem compact_recurrence {s : ℝ} (hs : s = -1 / 4 ∨ 2 < s) (p : ℕ → ℝ) :
    CompactRecurrence s p (compactCoeff s p) := by
  refine ⟨by rw [compactCoeff, dite_eq_left rfl], ?_⟩
  intro n hn
  have nz : n * ((n : ℝ)-1+2*s) ≠ 0 := by
    refine mul_ne_zero (by positivity) ?_
    rcases hs with h|h
    · by_cases e : n = 1
      · norm_num [e, h]
      have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    · have : (0 : ℝ) < n := by positivity
      linarith
  rw [compact_unfold s p n hn, mul_div_cancel₀ _ nz]

def tailIndex (C : ℝ) := 1/2 + Real.sqrt (6 + (C-4)^2/64)

def nearCoeffs (C : ℝ) := compactCoeff (-1/4) (leftP C)
def farCoeffs (C : ℝ) := compactCoeff (tailIndex C) (rightP C)

theorem tail_index_gt (C : ℝ) : 2 < tailIndex C := by
  have h : 2 < Real.sqrt (6 + (C-4)^2/64) := by
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).2
    nlinarith [sq_nonneg (C-4)]
  unfold tailIndex
  linarith

private theorem coefficient_continuous {s : ℝ → ℝ} {p : ℝ → ℕ → ℝ}
    (cs : Continuous s) (cp : ∀ n, Continuous (fun C => p C n))
    (hs : ∀ C, s C = -1 / 4 ∨ 2 < s C) (n : ℕ) :
    Continuous (fun C => compactCoeff (s C) (p C) n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp only [hn, (compact_recurrence (hs _) _).1]
      exact continuous_const
    have pos : 0 < n := Nat.pos_of_ne_zero hn
    simp_rw [compact_unfold _ _ n pos]
    refine Continuous.div (continuous_finsetSum _ fun i _ =>
      (cp _).mul (ih (n-1-i) (by omega))) (by fun_prop) ?_
    intro C
    refine mul_ne_zero (by positivity) ?_
    rcases hs C with h|h
    · by_cases e : n = 1
      · norm_num [e, h]
      have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    · have : (0 : ℝ) < n := by positivity
      linarith

private theorem mid_continuous {s : ℝ → ℝ} {p : ℝ → ℕ → ℝ}
    (cs : Continuous s) (cp : ∀ n, Continuous (fun C => p C n))
    (hs : ∀ C, s C = -1 / 4 ∨ 2 < s C)
    (hp : ∀ C ∈ Icc thresholdLo thresholdHi, ∀ n : ℕ, |p C n| ≤ 32 * ((n : ℝ)+1)) :
    let a := fun C => compactCoeff (s C) (p C)
    ContinuousOn (fun C => midpointValue (a C)) (Icc thresholdLo thresholdHi) ∧
    ContinuousOn (fun C => midpointMoment (a C)) (Icc thresholdLo thresholdHi) := by
  intro a
  have cn (n) : Continuous (fun C => a C n) := coefficient_continuous cs cp hs n
  let bound := fun C => ∑ n ∈ Finset.range 24, |a C n| * (3/4 : ℝ)^n
  have cb : Continuous bound := continuous_finsetSum _ fun n _ =>
    (cn n).abs.mul continuous_const
  obtain ⟨K, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cb.continuousOn (s := Icc thresholdLo thresholdHi))
  have maj (C) (hc : C ∈ Icc thresholdLo thresholdHi) (n : ℕ) :
      |a C n| * (3/4 : ℝ)^n ≤ K := by
    have lower : -1/4 ≤ s C := by rcases hs C with h|h <;> linarith
    apply compact_majorant lower (hp C hc) (compact_recurrence (hs C) _) _ n
    intro i hi
    apply le_trans _ ((le_abs_self _).trans (by simpa using hk C hc : |bound C| ≤ K))
    exact Finset.single_le_sum (f := fun n => |a C n| * (3/4 : ℝ)^n)
      (fun _ _ => by positivity) (Finset.mem_range.mpr hi)
  constructor
  · exact continuousOn_tsum (fun n => ((cn n).mul continuous_const).continuousOn)
      (geom.mul_left K).summable (fun n C hc => mid_bound (maj C hc) n)
  · exact continuousOn_tsum
      (fun n => (continuous_const.mul ((cn n).mul continuous_const)).continuousOn)
      (moment.mul_left K).summable (fun n C hc => moment_bound (maj C hc) n)

def compactMismatch (C : ℝ) :=
  let a := nearCoeffs C
  let b := farCoeffs C
  Neg.neg (midpointValue a * (tailIndex C * midpointValue b + midpointMoment b) +
    (-1/4 * midpointValue a + midpointMoment a) * midpointValue b)

theorem mismatch_continuous :
    ContinuousOn compactMismatch (Icc thresholdLo thresholdHi) := by
  have cs : Continuous tailIndex := by unfold tailIndex; fun_prop
  have l := mid_continuous (s := fun _ => -1/4) (p := leftP) continuous_const
    (by intro n; unfold leftP poleCoefficient; fun_prop) (fun _ => Or.inl rfl)
    (fun _ h n => (compact_coefficients h n).1)
  have r := mid_continuous (p := rightP) cs
    (by intro n; unfold rightP poleCoefficient; fun_prop) (fun C => Or.inr (tail_index_gt C))
    (fun _ h n => (compact_coefficients h n).2)
  exact ((l.1.mul ((cs.continuousOn.mul r.1).add r.2)).add
    (((continuousOn_const.mul l.1).add l.2).mul r.1)).neg

def MomentBox (a : ℕ → ℝ) (K : ℝ) (m : ℕ) (v d : ℝ) : Prop :=
  |v - ∑ n ∈ Finset.range m, a n * (1/2 : ℝ)^n| ≤ K * (2/3 : ℝ)^m * 3 ∧
  |d - ∑ n ∈ Finset.range m, (n : ℝ) * (a n * (1/2 : ℝ)^n)| ≤
    K * (2/3 : ℝ)^m * (6 + m*3)

/-- The finite input uses two prefix bounds and one strict interval comparison.
The sign σ is positive at the upper endpoint. -/
def EndpointTest (C σ : ℝ) : Prop :=
  ∃ (K L : ℝ) (m : ℕ),
    (∀ n < 24, |nearCoeffs C n| * (3/4 : ℝ)^n ≤ K) ∧
    (∀ n < 24, |farCoeffs C n| * (3/4 : ℝ)^n ≤ L) ∧
    ∀ a b c d : ℝ, MomentBox (nearCoeffs C) K m a b →
      MomentBox (farCoeffs C) L m c d →
      0 < σ * (-(a * (tailIndex C * c + d) + (-1/4 * a + b) * c))

theorem endpoint_sign {C σ : ℝ} (hc : C ∈ Icc thresholdLo thresholdHi)
    (test : EndpointTest C σ) : 0 < σ * compactMismatch C := by
  obtain ⟨K, L, m, l, r, sign⟩ := test
  apply sign
  · exact compact_remainder (compact_majorant (le_refl (-1/4))
      (fun n => (compact_coefficients hc n).1)
      (compact_recurrence (Or.inl rfl) _) l) m
  · exact compact_remainder (compact_majorant (by linarith [tail_index_gt C])
      (fun n => (compact_coefficients hc n).2)
      (compact_recurrence (Or.inr (tail_index_gt C)) _) r) m

def MidpointJets (C : ℝ) (v w g h : ℝ → ℂ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    v (1/2) = A * (midpointValue (nearCoeffs C) : ℂ) ∧
    w (1/2) = 2*A * ((-1/4 * midpointValue (nearCoeffs C) +
      midpointMoment (nearCoeffs C) : ℝ) : ℂ) ∧
    g (1/2) = B * (midpointValue (farCoeffs C) : ℂ) ∧
    h (1/2) = -2*B * ((tailIndex C * midpointValue (farCoeffs C) +
      midpointMoment (farCoeffs C) : ℝ) : ℂ)

theorem threshold_from_jets {v w g h : ℝ → ℝ → ℂ} {f : ℝ → ℂ → ℂ}
    (ends : ∀ C ∈ Icc thresholdLo thresholdHi, CompactEnds C (f C) (v C) (w C) (g C) (h C))
    (jets : ∀ C ∈ Icc thresholdLo thresholdHi, MidpointJets C (v C) (w C) (g C) (h C))
    (lo : EndpointTest thresholdLo (-1)) (hi : EndpointTest thresholdHi 1) :
    ∃ C ∈ Ioo thresholdLo thresholdHi, NeutralSolution C (f C) := by
  refine compact_threshold ends ?_ mismatch_continuous ?_ ?_
  · intro C hc
    obtain ⟨A, B, ha, hb, a, b, c, d⟩ := jets C hc
    refine ⟨2*A*B, by positivity, ?_⟩
    rw [compactMinor, a, b, c, d]
    simp only [compactMismatch, ofReal_mul, ofReal_neg, ofReal_add, ofReal_ofNat]
    ring
  · simpa using endpoint_sign ⟨le_rfl, threshold_window.2.1.le⟩ lo
  · simpa using endpoint_sign ⟨threshold_window.2.1.le, le_rfl⟩ hi

end
end GororobaMath.Cataldo
