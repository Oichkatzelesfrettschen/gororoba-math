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


theorem radial_determinant (s : ℂ) (H D Q G E T : Bidisk) (p : ℂ × ℂ) (z r : ℂ)
    (hr : r ≠ 0) (hn : determinant s H D Q G E T p z ≠ 0) :
    let L := logColumn s H D p z
    let M := logColumn (-s) G E p z
    let A := logSlope s H D Q p z
    let B := logSlope (-s) G E T p z
    exp (z / 2) * L * (exp (z / 2) / r * (B + M / 2)) -
      exp (z / 2) / r * (A + L / 2) * (exp (z / 2) * M) ≠ 0 := by
  convert mul_ne_zero (div_ne_zero (pow_ne_zero 2 (exp_ne_zero (z / 2))) hr) hn using 1
  unfold determinant
  ring

/-- The signed centers move together. The constant mode on the positive
branch stays away from the second root of the diagonal equation. -/
theorem small_opposite {s : ℂ} {H D G E : ℂ × Bidisk → Bidisk}
    (hs : ∀ᶠ r in 𝓝 s, ∀ k : ℤ, (k : ℂ) + r ≠ 0)
    (hp : MovingColumn s H D) (hm : MovingColumn (-s) G E) :
    ∀ᶠ x in 𝓝 (s, (0 : Bidisk)),
      let r := x.1
      let h := H x
      let d := D x
      let g := G (-r, x.2)
      let e := E (-r, x.2)
      r + d (0, 0) ≠ 0 ∧
      ∃ Q T : Bidisk, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        r / 2 + readSeries p d = -(-r / 2 + readSeries p e) ∧
        determinant r h d Q g e T p 0 ≠ 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) (‖logPeriod‖ + 1),
          determinant r h d Q g e T p z = determinant r h d Q g e T p 0 ∧
          HasDerivAt (logColumn r h d p) (logSlope r h d Q p z) z ∧
          HasDerivAt (logColumn (-r) g e p) (logSlope (-r) g e T p z) z := by
  obtain ⟨hh, hd, h₀, d₀, hsol⟩ := hp
  obtain ⟨hg, he, g₀, e₀, gsol⟩ := hm
  let F := fun x : ℂ × Bidisk => (-x.1, x.2)
  let x₀ := (s, (0 : Bidisk))
  have cf : ContinuousAt F x₀ := by unfold F; fun_prop
  have sn : s ≠ 0 := by simpa using hs.self_of_nhds 0
  have a := (readSeries 0).continuous.continuousAt.comp hh.continuousAt
  have b := (readSeries 0).continuous.continuousAt.comp hd.continuousAt
  have c := (readSeries 0).continuous.continuousAt.comp (hg.continuousAt.comp (f := F) cf)
  have d := (readSeries 0).continuous.continuousAt.comp (he.continuousAt.comp (f := F) cf)
  have sm : ∀ᶠ x in 𝓝 x₀, ‖readSeries 0 (D x) + readSeries 0 (E (F x))‖ < 1 :=
    (b.add d).norm.eventually (gt_mem_nhds (by simp [F, d₀, e₀]))
  have ne : ∀ᶠ x in 𝓝 x₀,
      (1 + readSeries 0 (H x)) * (1 + readSeries 0 (G (F x))) *
        (-x.1 + readSeries 0 (E (F x)) - readSeries 0 (D x)) ≠ 0 :=
    (((continuousAt_const.add a).mul (continuousAt_const.add c)).mul
      ((continuousAt_fst.neg.add d).sub b)).eventually_ne (by simp [F, h₀, g₀, d₀, e₀, sn])
  have nz : ∀ᶠ x in 𝓝 x₀, x.1 + D x (0, 0) ≠ 0 :=
    (continuousAt_fst.add (readZero.continuous.continuousAt.comp hd.continuousAt)).eventually_ne
      (by simp [d₀, sn])
  filter_upwards [hsol, cf.tendsto.eventually gsol, sm, ne, nz, hs.prod_inl_nhds (0 : Bidisk)]
    with x hu hv hsm hne hn hx
  refine ⟨hn, opposite hx ?_ hu.1 hv.1 hsm hne⟩
  intro k eq
  have e := hx (-k)
  rw [Int.cast_neg] at e
  apply e
  linear_combination -eq

end

end GororobaMath.Cataldo
