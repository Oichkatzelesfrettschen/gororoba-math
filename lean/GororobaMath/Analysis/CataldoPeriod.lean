/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoRadial

/-!
# The period of the two signed columns

One imaginary period returns both bidisk coordinates. The Wronskian
then multiplies by the exponential of the sum of the two corrections
times the period. A nonzero constant Wronskian forces this sum to be
an integer. Smallness at the origin selects zero.
-/

@[expose] public section

open Filter Topology Complex Set

namespace GororobaMath.Cataldo

noncomputable section

def logPeriod : ℂ := 2 * Real.pi * I

private theorem tiny {x : ℂ} (hx : ‖x‖ < 1) (he : exp (x * logPeriod) = 1) : x = 0 := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp he
  have hlogPeriod : logPeriod ≠ 0 := by
    unfold logPeriod
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have eq : x = n := mul_right_cancel₀ hlogPeriod hn
  rw [eq] at hx ⊢
  by_contra h
  have hn' : n ≠ 0 := by exact_mod_cast h
  have ha : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn'
  rw [← ofReal_intCast, norm_real, Real.norm_eq_abs] at hx
  exact hx.not_ge ha

private theorem full_disk {P : ℂ × ℂ → Prop} (hp : ∀ᶠ p in 𝓝 0, P p) :
    ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ∀ z ∈ Metric.ball (0 : ℂ) (‖logPeriod‖ + 1), P (orbit p z) := by
  obtain ⟨U, hU, ho, h₀⟩ := mem_nhds_iff.mp hp
  have h : IsOpen ((fun t : (ℂ × ℂ) × ℂ => orbit t.1 t.2) ⁻¹' U) :=
    ho.preimage (by unfold orbit; fun_prop)
  have sub : ({0} : Set (ℂ × ℂ)) ×ˢ Metric.closedBall (0 : ℂ) (‖logPeriod‖ + 1) ⊆
      (fun t : (ℂ × ℂ) × ℂ => orbit t.1 t.2) ⁻¹' U := by
    rintro ⟨p,z⟩ ⟨hp', _⟩
    change p = 0 at hp'
    simpa [hp', orbit] using! h₀
  obtain ⟨A, B, ha, _, ha₀, hb, hab⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) h sub
  filter_upwards [ha.mem_nhds (ha₀ (mem_singleton _))] with p hpa z hz
  exact hU (hab (show (p,z) ∈ A ×ˢ B from ⟨hpa, hb (Metric.ball_subset_closedBall hz)⟩))

def determinant (s : ℂ) (H D Q G E T : Bidisk) (p : ℂ × ℂ) (z : ℂ) :=
  logColumn s H D p z * logSlope (-s) G E T p z -
    logSlope s H D Q p z * logColumn (-s) G E p z

private theorem return_factor (s : ℂ) (H D Q G E T : Bidisk) (p : ℂ × ℂ) :
    determinant s H D Q G E T p logPeriod =
      exp ((readSeries p D + readSeries p E) * logPeriod) * determinant s H D Q G E T p 0 := by
  have ep : exp logPeriod = 1 := exp_two_pi_mul_I
  have e : orbit p logPeriod = p := by simp [orbit, exp_neg, ep]
  have z : orbit p 0 = p := by simp [orbit]
  have eq : (readSeries p D + readSeries p E) * logPeriod =
      (s / 2 + readSeries p D) * logPeriod + (-s / 2 + readSeries p E) * logPeriod := by ring
  simp only [determinant, logColumn, logSlope, along, e, z, mul_zero, exp_zero, eq, exp_add]
  ring

private theorem initial_slope (s : ℂ) (H D Q : Bidisk)
    (h : HasDerivAt (logColumn s H D 0) (logSlope s H D Q 0 0) 0) :
    logSlope s H D Q 0 0 = (s / 2 + readSeries 0 D) * (1 + readSeries 0 H) := by
  apply h.unique
  have hd := (((hasDerivAt_id' (0 : ℂ)).const_mul (s / 2 + readSeries 0 D)).cexp).mul_const
    (1 + readSeries 0 H)
  have e : ∀ z, orbit 0 z = 0 := by intro z; simp [orbit]
  unfold logColumn along
  simpa only [e, mul_zero, exp_zero, mul_one, one_mul] using! hd

/-- Nonzero determinant and opposite exponents on a common neighborhood.
The two base-point checks hold for all small normalized solutions. -/
theorem opposite {s : ℂ} {u H D G E : Bidisk}
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0) (ht : ∀ k : ℤ, (k : ℂ) + -s ≠ 0)
    (hp : ColumnAt s u H D) (hm : ColumnAt (-s) u G E)
    (hsmall : ‖readSeries 0 D + readSeries 0 E‖ < 1)
    (hn : (1 + readSeries 0 H) * (1 + readSeries 0 G) *
      (-s + readSeries 0 E - readSeries 0 D) ≠ 0) :
    ∃ Q T : Bidisk, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
      s / 2 + readSeries p D = -(-s / 2 + readSeries p E) ∧
      determinant s H D Q G E T p 0 ≠ 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) (‖logPeriod‖ + 1),
        determinant s H D Q G E T p z = determinant s H D Q G E T p 0 ∧
        HasDerivAt (logColumn s H D p) (logSlope s H D Q p z) z ∧
        HasDerivAt (logColumn (-s) G E p) (logSlope (-s) G E T p z) z := by
  obtain ⟨Q, hQ⟩ := log_system hs hp
  obtain ⟨T, hT⟩ := log_system ht hm
  have e (p : ℂ × ℂ) : orbit p 0 = p := by simp [orbit]
  have h₁ := initial_slope _ _ _ _ (hQ.self_of_nhds 0 0 (e 0)).2.1
  have h₂ := initial_slope _ _ _ _ (hT.self_of_nhds 0 0 (e 0)).2.1
  have init : determinant s H D Q G E T 0 0 ≠ 0 := by
    rw [determinant, h₁, h₂]
    simp only [logColumn, along, e, mul_zero, exp_zero, one_mul]
    convert hn using 2
    ring
  have cr (f) : ContinuousAt (fun p => readSeries p f) 0 :=
    read_analytic.continuousAt.clm_apply continuousAt_const
  have cd : ContinuousAt (fun p => determinant s H D Q G E T p 0) 0 := by
    simp only [determinant, logColumn, logSlope, along, e, mul_zero, exp_zero, one_mul]
    fun_prop
  have sm := ((cr D).add (cr E)).norm.eventually (gt_mem_nhds hsmall)
  refine ⟨Q, T, ?_⟩
  filter_upwards [full_disk hQ, full_disk hT, cd.eventually_ne init, sm] with p plus minus hne hlt
  let U := Metric.ball (0 : ℂ) (‖logPeriod‖ + 1)
  have h0 : (0 : ℂ) ∈ U := Metric.mem_ball_self (by positivity)
  have hlogPeriod : logPeriod ∈ U := by simp [U]
  have pos (z) (hz : z ∈ U) := (plus z hz p z rfl).2
  have neg (z) (hz : z ∈ U) := (minus z hz p z rfl).2
  have eq (z) (hz : z ∈ U) : determinant s H D Q G E T p z = determinant s H D Q G E T p 0 := by
    apply complex_wronskian_constant Metric.isOpen_ball (convex_ball (0 : ℂ) _).isPreconnected
      _ _ _ _ (fun z => s ^ 2 / 4 + along p u z) (fun t h => (pos t h).1)
      (fun t h => (neg t h).1) (fun t h => (pos t h).2) _ hz h0
    intro t h
    simpa only [neg_sq, along] using (neg t h).2
  have ret := eq logPeriod hlogPeriod
  rw [return_factor] at ret
  have he := tiny hlt (mul_right_cancel₀ hne (ret.trans (one_mul _).symm))
  change readSeries p D + readSeries p E = 0 at he
  exact ⟨by linear_combination he, hne, fun z hz => ⟨eq z hz, (pos z hz).1, (neg z hz).1⟩⟩

/-- The two base-point tests follow from continuity of the normalized
branches, for all small inputs at the two fixed centers. -/
theorem small_opposite {s : ℂ} {H D G E : ℂ × Bidisk → Bidisk}
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0)
    (hp : MovingColumn s H D) (hm : MovingColumn (-s) G E) :
    ∀ᶠ u in 𝓝 (0 : Bidisk),
      let h := H (s, u)
      let d := D (s, u)
      let g := G (-s, u)
      let e := E (-s, u)
      ∃ Q T : Bidisk, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        s / 2 + readSeries p d = -(-s / 2 + readSeries p e) ∧
        determinant s h d Q g e T p 0 ≠ 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) (‖logPeriod‖ + 1),
          determinant s h d Q g e T p z = determinant s h d Q g e T p 0 ∧
          HasDerivAt (logColumn s h d p) (logSlope s h d Q p z) z ∧
          HasDerivAt (logColumn (-s) g e p) (logSlope (-s) g e T p z) z := by
  obtain ⟨hh, hd, h₀, d₀, hsol⟩ := hp
  obtain ⟨hg, he, g₀, e₀, gsol⟩ := hm
  have cont (r : ℂ) : ContinuousAt (fun u : Bidisk => (r, u)) 0 := by fun_prop
  have read (r : ℂ) (F : ℂ × Bidisk → Bidisk) (hf : AnalyticAt ℂ F (r, 0)) :
      ContinuousAt (fun u => readSeries 0 (F (r, u))) 0 :=
    (readSeries 0).continuous.continuousAt.comp (hf.continuousAt.comp (cont r))
  have sn : s ≠ 0 := by simpa using hs 0
  have ht (k : ℤ) : (k : ℂ) + -s ≠ 0 := by
    have h := hs (-k)
    rw [Int.cast_neg] at h
    intro eq
    apply h
    linear_combination -eq
  have a := read _ H hh
  have b := read _ D hd
  have c := read _ G hg
  have d := read _ E he
  have sm : ∀ᶠ u in 𝓝 (0 : Bidisk), ‖readSeries 0 (D (s, u)) + readSeries 0 (E (-s, u))‖ < 1 :=
    (b.add d).norm.eventually (gt_mem_nhds (by simp [d₀, e₀]))
  have ne : ∀ᶠ u in 𝓝 (0 : Bidisk),
      (1 + readSeries 0 (H (s, u))) * (1 + readSeries 0 (G (-s, u))) *
        (-s + readSeries 0 (E (-s, u)) - readSeries 0 (D (s, u))) ≠ 0 :=
    (((continuousAt_const.add a).mul (continuousAt_const.add c)).mul
      ((continuousAt_const.add d).sub b)).eventually_ne (by simp [h₀, g₀, d₀, e₀, sn])
  filter_upwards [(cont s).tendsto.eventually hsol, (cont (-s)).tendsto.eventually gsol, sm, ne]
    with u hu hv hsm hne using opposite hs ht hu.1 hv.1 hsm hne

end

end GororobaMath.Cataldo
