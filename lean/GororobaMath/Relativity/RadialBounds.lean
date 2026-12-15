/- SPDX - License - Identifier: Apache - 2.0 -/
module

public import GororobaMath.Relativity.StressLimits
public import GororobaMath.Relativity.CataldoTidal

/-!
# Necessary bounds for two radial arms, stress matching and loaded motion

The arm comparison uses normalized radius and the reduced cold radial constraint.
The motion estimate uses proper time in length units on a supplied path.
-/

@[expose] public section
namespace Relativity.RadialBounds
open Set Topology Real CataldoWormhole
noncomputable section

/-- An integrating factor makes the derivative strictly negative at any
negative interior minimum. Only the negative set needs a slope bound. -/
theorem noReturn {a b C : ℝ} (Z D : ℝ → ℝ) (ab : a < b) (hb : b < 1)
    (hc : ContinuousOn Z (Icc a 1)) (start : Z a = 0) (finish : Z 1 = 0)
    (hd : ∀ r ∈ Ioo a 1, HasDerivAt Z (D r) r)
    (early : ∀ r ∈ Ioo a b, D r < 0)
    (slope : ∀ r ∈ Ioo a 1, Z r < 0 → D r + C * Z r ≤ 0) : False := by
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope Z D ab
    (hc.mono (Icc_subset_Icc_right hb.le))
    (fun r hr => hd r ⟨hr.1, hr.2.trans hb⟩)
  have neg := early x hx
  rw [eq, start, sub_zero, div_lt_iff₀ (sub_pos.mpr ab), zero_mul] at neg
  let W := fun r => exp ((C + 1) * r) * Z r
  have mem : b ∈ Icc a 1 := ⟨ab.le, hb.le⟩
  have cw : ContinuousOn W (Icc a 1) :=
    (show Continuous (fun x : ℝ => exp ((C + 1) * x)) by fun_prop).continuousOn.mul hc
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMinOn ⟨b, mem⟩ cw
  have n : W r < 0 := lt_of_le_of_lt (hm mem) (mul_neg_of_pos_of_neg (exp_pos _) neg)
  have nz := neg_of_mul_neg_right n (exp_pos _).le
  have inner : r ∈ Ioo a 1 := by
    exact ⟨hr.1.lt_of_ne (by rintro rfl; linarith), hr.2.lt_of_ne (by rintro rfl; linarith)⟩
  have e := (hm.isLocalMin (Icc_mem_nhds inner.1 inner.2)).hasDerivAt_eq_zero
    ((((hasDerivAt_id' r).const_mul (C + 1)).exp).mul (hd r inner))
  have bad := mul_neg_of_pos_of_neg (exp_pos ((C + 1) * r))
    (show D r + C * Z r + Z r < 0 from add_neg_of_nonpos_of_neg (slope r inner nz) nz)
  linarith

/-- The shared charge cancels in the difference of the constraints.
A negative speed gap orders the lapse combinations even if g changes sign. -/
theorem orderedFlux {v u h g d C : ℝ} (hv : 0 < v) (hu : 0 < u) (hh : 0 < h)
    (hd : 0 < d) (gap : v ^ 2 - u ^ 2 < 0)
    (constraint : h ^ 2 - g ^ 2 = -d * (v ^ 2 - u ^ 2))
    (cap : h / (v + u) ≤ C) :
    C * (v ^ 2 - u ^ 2) ≤ v * h - u * g := by
  have ge : g ≤ h := by
    have pos := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hd) gap
    by_contra! lt
    nlinarith
  have lt : v < u := by nlinarith
  have bound := (div_le_iff₀ (add_pos hv hu)).mp cap
  nlinarith [mul_le_mul_of_nonpos_left bound (sub_nonpos.mpr lt.le),
    mul_le_mul_of_nonneg_left ge hu.le]

/-- Radius runs from a common minimum a to the critical sphere 1.
v, u are the outward speeds. h, g denote the two values of (log N)′ + r r′
with proper outward derivatives. The initial opposite signs persist to b.
The derivative input comes from StressLimits.compareArms. -/
theorem excludePair {a b : ℝ} (v u h g : ℝ → ℝ) (ab : a < b) (hb : b < 1)
    (cv : ContinuousOn v (Icc a 1)) (cu : ContinuousOn u (Icc a 1))
    (ch : ContinuousOn h (Icc a 1)) (base : v a = u a)
    (pos : ∀ r ∈ Ioc a 1, 0 < v r ∧ 0 < u r ∧ 0 < h r)
    (opposite : ∀ r ∈ Ioo a b, g r < 0)
    (constraint : ∀ r ∈ Ioo a 1,
      h r ^ 2 - g r ^ 2 = -(1 - r ^ 2) * (v r ^ 2 - u r ^ 2))
    (weight : ∀ r ∈ Ioo a 1, r ^ 2 < 1)
    (law : ∀ r ∈ Ioo a 1, HasDerivAt
      (fun x => (1 - x ^ 2) * exp (-(x ^ 2)) * (v x ^ 2 - u x ^ 2))
      (-2 * ((1 - r ^ 2) * exp (-(r ^ 2))) * (v r * h r - u r * g r)) r) : False := by
  have sub : Icc b 1 ⊆ Icc a 1 := Icc_subset_Icc_left ab.le
  have den : ∀ r ∈ Icc b 1, 0 < v r + u r := by
    intro r hr
    obtain ⟨p, q, _⟩ := pos r ⟨ab.trans_le hr.1, hr.2⟩
    exact add_pos p q
  obtain ⟨x, hx, cap⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le)
    ((ch.mono sub).div ((cv.add cu).mono sub) (fun r hr => (den r hr).ne'))
  let C := h x / (v x + u x)
  have cp : 0 < C := div_pos (pos x ⟨ab.trans_le hx.1, hx.2⟩).2.2 (den x hx)
  have early : ∀ r ∈ Ioo a b, -2 * ((1 - r ^ 2) * exp (-(r ^ 2))) * (v r * h r - u r * g r) < 0 := by
    intro r hr
    obtain ⟨p, q, s⟩ := pos r ⟨hr.1, (hr.2.trans hb).le⟩
    have wp := mul_pos (sub_pos.mpr (weight r ⟨hr.1, hr.2.trans hb⟩)) (exp_pos (-(r ^ 2)))
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) wp)
      (sub_pos.mpr ((mul_neg_of_pos_of_neg q (opposite r hr)).trans (mul_pos p s)))
  refine noReturn (C := 2 * C) _ _ ab hb ?_ ?_ ?_ law early ?_
  · exact (show Continuous (fun x : ℝ => (1 - x ^ 2) * exp (-(x ^ 2))) by fun_prop).continuousOn.mul
      ((cv.pow 2).sub (cu.pow 2))
  · rw [base, sub_self, mul_zero]
  · norm_num
  intro r hr hn
  by_cases rb : r < b
  · exact (add_neg (early r ⟨hr.1, rb⟩)
      (mul_neg_of_pos_of_neg (by positivity) hn)).le
  obtain ⟨p, q, s⟩ := pos r ⟨hr.1, hr.2.le⟩
  have d := sub_pos.mpr (weight r hr)
  have wp := mul_pos d (exp_pos (-(r ^ 2)))
  have gap := neg_of_mul_neg_right hn wp.le
  have bound := orderedFlux (C := C) p q s d gap (constraint r hr)
    (cap (show r ∈ Icc b 1 from ⟨le_of_not_gt rb, hr.2.le⟩))
  linarith [mul_le_mul_of_nonneg_left bound wp.le]

/-- The energy budget includes any increase from propulsion. The lapse
3r / (3r + a) reaches its minimum at the throat. -/
theorem boostBudget {a r γ B : ℝ} (ha : 0 < a) (hr : a ≤ r)
    (energy : |γ| * (3 * r / (3 * r + a)) ≤ B) : γ ^ 2 ≤ (4 * B / 3) ^ 2 := by
  have p : 0 < r := ha.trans_le hr
  have m : (3:ℝ) / 4 ≤ 3 * r / (3 * r + a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have bound := (mul_le_mul_of_nonneg_left m (abs_nonneg γ)).trans energy
  rw [← sq_abs γ]
  exact pow_le_pow_left₀ (abs_nonneg γ) (by linarith) _

/-- A continuous displacement attains its peak. Evaluate the loaded
integral equation there and absorb the curvature feedback on a short segment. -/
theorem loadedMotion {E F T : ℝ} (he : 0 ≤ E) (hf : 0 ≤ F) (ht : 0 ≤ T)
    (short : E * T ^ 2 < 2) (K f u : ℝ → ℝ) (v : ℝ)
    (cu : ContinuousOn u (Icc 0 T))
    (bounds : ∀ t ∈ Icc 0 T, |K t| ≤ E ∧ |f t| ≤ F)
    (integrable : ∀ t ∈ Icc 0 T, IntervalIntegrable
      (fun s => (t - s) * (f s - K s * u s)) MeasureTheory.volume 0 t)
    (law : ∀ t ∈ Icc 0 T,
      u t = u 0 + t * v + ∫ s in (0 : ℝ)..t, (t - s) * (f s - K s * u s)) :
    ∀ x ∈ Icc 0 T, |u x| ≤ (|u 0| + T * |v| + F * T ^ 2 / 2) / (1 - E * T ^ 2 / 2) := by
  obtain ⟨t, h, peak⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) cu.abs
  let M := F + E * |u t|
  have m : 0 ≤ M := by unfold M; positivity
  have bound : |∫ s in (0 : ℝ)..t, (t - s) * (f s - K s * u s)| ≤ M * t ^ 2 / 2 := by
    apply (intervalIntegral.abs_integral_le_integral_abs h.1).trans
    have cc : Continuous (fun s => (t - s) * M) := by fun_prop
    apply (intervalIntegral.integral_mono_on h.1 (integrable t h).abs
      (cc.intervalIntegrable _ _) ?_).trans
    · rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      simp only [sub_zero, smul_eq_mul, zero_pow (by decide : 2 ≠ 0)]
      exact le_of_eq (by ring)
    · intro s hs
      have mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans h.2⟩
      obtain ⟨k, l⟩ := bounds s mem
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
      apply (abs_sub (f s) (K s * u s)).trans
      rw [abs_mul]
      exact add_le_add l (mul_le_mul k (peak mem) (abs_nonneg _) he)
  have a : |u t| ≤ |u 0| + T * |v| + M * T ^ 2 / 2 := by
    rw [law t h]
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_add_le _ _).trans ?_) (bound.trans ?_)
    · rw [abs_mul, abs_of_nonneg h.1]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.2 (abs_nonneg _))
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 _) m) (by norm_num)
  intro x hx
  apply (show |u x| ≤ |u t| from peak hx).trans
  rw [le_div_iff₀ (by linarith : 0 < 1 - E * T ^ 2 / 2)]
  unfold M at a
  linarith

/-- Preserve the common calibration variables U and V in a linear
stress contraction. Use coefficient differences from central values. -/
theorem calibration {α β U V d e : ℝ} (A B : ℝ)
    (first : 4 * α + 2 * β = U) (second : 16 * α + 4 * β = V)
    (hu : |U| ≤ d) (hv : |V| ≤ e) :
    |A * α + B * β| ≤ |B - A / 4| * d + |A / 8 - B / 4| * e := by
  have eq : A * α + B * β = (B - A / 4) * U + (A / 8 - B / 4) * V := by
    rw [← first, ← second]
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

/-- In units with stress multiplied by 8πG, p is the entire pressure.
A slow tail b / r⁴, calibration shift c / r⁴ and bounded faster remainder
must jointly pay the mismatch at every positive test radius. -/
theorem pressureBudget {a b c r p M D : ℝ} (hr : 0 < r)
    (matchP : p = -a ^ 2 / r ^ 4) (tail : |r ^ 5 * p - r * (b + c)| ≤ M) (cal : |c| ≤ D) :
    r * |b + a ^ 2| ≤ M + r * D := by
  have eq : r * (b + a ^ 2) = -(r ^ 5 * p - r * (b + c)) + -(r * c) := by
    rw [matchP]
    field_simp
    ring
  rw [← abs_of_pos hr, ← abs_mul, eq]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_neg, abs_mul]
  exact add_le_add tail (mul_le_mul_of_nonneg_left cal (abs_nonneg _))

/-- Rescale the field, its derivatives and the linear boundary terms
together. L is the value of the linear operator and k the spatial
quartic weight. The same dimensionless history sets the sign threshold. -/
theorem scalarScaling {s L k u ξ r : ℝ} (hs : 0 < s)
    (unit : L + k * u ^ 3 = 0) :
    L / s + s ^ 2 * k * (u / s) ^ 3 = 0 ∧
      (0 < 1 - ξ * ((u / s) / r) ^ 2 ↔ ξ * (u / r) ^ 2 < s ^ 2) := by
  constructor
  · field_simp
    simpa only [mul_zero] using unit
  · rw [sub_pos, div_right_comm, div_pow (u / r) s, ← mul_div_assoc,
      div_lt_iff₀ (by positivity : 0 < s ^ 2), one_mul]

/-- A lower bound on the local potential converts an upper bound on
total energy into a kinetic budget after summing over the other sites. -/
theorem potentialFloor {V k : ℝ} (u : ℝ) (hk : 0 < k) :
    -(min V 0) ^ 2 / (4 * k) ≤ V * u ^ 2 / 2 + k * u ^ 4 / 4 := by
  rcases le_total V 0 with h | h
  · rw [min_eq_left h, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (V + k * u ^ 2)]
  · rw [min_eq_right h, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div]
    positivity

/-- For a unit - coupling field on a fixed grid, let y be the nearest
sample with absolute error δ and S a bound on physical field speed.
The sample spacing is at most 2d and both endpoints are sampled. -/
theorem sampleMargin {φ : ℝ → ℝ} {a b x y z δ S d ξ lam : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (near : |x - y| ≤ d)
    (sample : |φ y - z| ≤ δ) (hs : 0 ≤ S) (hξ : 0 ≤ ξ)
    (speed : ∀ t ∈ Icc a b, HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ S)
    (margin : ξ * (|z| + δ + S * d) ^ 2 < lam) : ξ * (φ x) ^ 2 < lam := by
  have lip : ‖φ x - φ y‖ ≤ S * ‖x - y‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (speed t ht).1.differentiableAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact (speed t ht).2) hy hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at lip
  have cap : |φ x| ≤ |z| + δ + S * d := by
    have e := abs_add_le (φ y - z) z
    rw [sub_add_cancel] at e
    have f := abs_add_le (φ x - φ y) (φ y)
    rw [sub_add_cancel] at f
    linarith [mul_le_mul_of_nonneg_left near hs]
  rw [← sq_abs (φ x)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) cap 2) hξ)
    margin

end
end Relativity.RadialBounds
