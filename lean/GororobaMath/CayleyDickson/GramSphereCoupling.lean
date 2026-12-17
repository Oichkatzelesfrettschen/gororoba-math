/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCountBridge
public import GororobaMath.CayleyDickson.GramRadius
public import GororobaMath.CayleyDickson.GramResponse
public import GororobaMath.CayleyDickson.GramWindowRate

/-! # Coupled compression of the uniform sphere through Gaussian vectors

One probability space carries an independent standard Gaussian vector of every dimension
`2 ^ j`. Its direction is uniform on the sphere of `Ambient j` and its radius over `√(2 ^ j)`
tends to one almost surely. At level `j = k + (h + 1)` the unit operand of the direction is the
Gaussian frequency-block operand divided by that radius, so the frequency-block window bound
majorizes the sphere window. The resulting witness of `CoupledCompression` removes the
compression hypothesis from the tail rate, the zero mass at four and the edge window bound
`7 r^(2/3)` of the limiting law, and with the window bound the fraction of Gram eigenvalues above
four converges almost surely for every family of uniform unit vectors.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter CayleyDickson CayleyDickson.Tower
open CayleyDickson.Tower.Projection.AllOrders
open scoped Topology

namespace GramLimit.High

variable {j k h : ℕ}

/-- Reading a Gaussian vector as a draw preserves the law. -/
theorem draw_law (e : j = k + (h + 1)) :
    MeasurePreserving (drawOf e) (Measure.pi fun _ : Fin (2 ^ j) => gaussianReal 0 1)
      (arrayLaw k h) := by
  have hp := measurePreserving_piCongrLeft (fun _ : Cell k h => gaussianReal 0 1)
    (cellEquiv e).symm
  have hc : MeasurePreserving (MeasurableEquiv.curry (BitVec k) (Bits (h + 1)) ℝ)
      (Measure.pi fun _ : Cell k h => gaussianReal 0 1) (arrayLaw k h) :=
    MeasurePreserving.symm _ (flatten_law k h)
  have hfun : drawOf e = MeasurableEquiv.curry (BitVec k) (Bits (h + 1)) ℝ ∘
      MeasurableEquiv.piCongrLeft (fun _ : Cell k h => ℝ) (cellEquiv e).symm := by
    funext ξ b u
    change ξ (cellEquiv e (b, u)) =
      MeasurableEquiv.piCongrLeft (fun _ : Cell k h => ℝ) (cellEquiv e).symm ξ (b, u)
    conv_rhs => rw [← (cellEquiv e).symm_apply_apply (b, u)]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rw [hfun]
  exact hc.comp hp

/-- The draw at level `j` after the frequency rotation of each row. -/
def rowDraw (e : j = k + (h + 1)) (ω : ∀ i : ℕ, Fin (2 ^ i) → ℝ) : Draw k h :=
  fun b => row b (drawOf e (ω j) b)

theorem rowDraw_law (e : j = k + (h + 1)) :
    MeasurePreserving (rowDraw e) gaussLaw (arrayLaw k h) := by
  exact (row_map_law.comp (draw_law e)).comp (gaussLaw_eval j)

theorem rowInv_rowDraw (e : j = k + (h + 1)) (ω : ∀ i : ℕ, Fin (2 ^ i) → ℝ) :
    rowInv k h (rowDraw e ω) = drawOf e (ω j) :=
  rowInv_row _

/-- The level bridge at a level given by an equation. -/
theorem level_bridge_eq (e : j = k + (h + 1)) (u₀ : Surface (Ambient j))
    (ξ : Fin (2 ^ j) → ℝ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ : ρ < ρ') (hρ1 : ρ' ≤ 1 / 2) :
    gramMeasure (unitOperand j (direction u₀ (WithLp.toLp 2 ξ)))
        {x : ℝ | |2 - ‖(WithLp.toLp 2 ξ : Ambient j)‖ / Real.sqrt (2 ^ j) * Real.sqrt x| ≤ ρ} ≤
      ENNReal.ofReal ((∑ i, if |2 - (|(dilationLin_isSymmetric
          (gaussLin k (h + 1) (drawOf e ξ))).eigenvalues rfl i|)| ≤ ρ' then (1 : ℝ) else 0) /
        (2 * 2 ^ j) + 2 / 2 ^ k) := by
  subst e
  exact level_bridge u₀ ξ hρ hρρ hρ1

end GramLimit.High

namespace GramLimit
open High

/-- The first basis vector of `Ambient j`, the direction assigned to the zero vector. -/
def pole (j : ℕ) : Surface (Ambient j) :=
  ⟨EuclideanSpace.single ⟨0, Nat.two_pow_pos j⟩ 1, by simp⟩

/-- The direction of the Gaussian vector of dimension `2 ^ j`. -/
def gaussDir (j : ℕ) (ω : ∀ i : ℕ, Fin (2 ^ i) → ℝ) : Surface (Ambient j) :=
  direction (pole j) (WithLp.toLp 2 (ω j))

theorem gaussDir_law (j : ℕ) :
    MeasurePreserving (gaussDir j) gaussLaw (uniformSphere (Ambient j)) := by
  have : Nonempty (Fin (2 ^ j)) := ⟨⟨0, Nat.two_pow_pos j⟩⟩
  exact (gaussian_direction (u₀ := pole j)).comp (gaussLaw_eval j)

theorem level_eq {n j : ℕ} (hj : n + 2 ≤ j) : j = (n + 1) + ((j - (n + 2)) + 1) := by
  omega

/-- The Gaussian directions satisfy coupled compression with the radius as the scale. -/
theorem gauss_coupled : CoupledCompression gaussLaw gaussDir := by
  refine ⟨fun j ω => ‖(WithLp.toLp 2 (ω j) : Ambient j)‖ / Real.sqrt (2 ^ j), radius_tendsto,
    ?_⟩
  intro n ρ δ hρ hρδ hδ
  have hρ'0 : 0 ≤ (ρ + δ) / 2 := by linarith
  have hρ'δ : (ρ + δ) / 2 < δ := by linarith
  have hk : 1 ≤ n + 1 := by omega
  have W : ∀ h : ℕ, _ := fun h => frequency_window (k := n + 1) (h := h) hk hρ'0 hρ'δ hδ
  choose Gf hGm hGi hGae hGint using W
  have hcount (j : ℕ) (hj : n + 2 ≤ j) : ∀ᵐ ω ∂gaussLaw,
      (∑ i, if |2 - (|(dilationLin_isSymmetric (gaussLin (n + 1) (j - (n + 2) + 1)
          (drawOf (level_eq hj) (ω j)))).eigenvalues rfl i|)| ≤ (ρ + δ) / 2
          then (1 : ℝ) else 0) ≤ Gf (j - (n + 2)) (rowDraw (level_eq hj) ω) := by
    filter_upwards [(rowDraw_law (level_eq hj)).quasiMeasurePreserving.ae (hGae _)] with ω hω
    rwa [rowInv_rowDraw] at hω
  have hcount0 {m : ℕ} (s : Fin m → ℝ) :
      0 ≤ ∑ i, if |2 - (|s i|)| ≤ (ρ + δ) / 2 then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  refine ⟨fun j => 2 * 2 ^ j, fun j ω => if hj : n + 2 ≤ j then
      Gf (j - (n + 2)) (rowDraw (level_eq hj) ω) else 0,
    fun j => by positivity, fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · by_cases hj : n + 2 ≤ j
    · simp only [hj, ↓reduceDIte]
      exact (hGm _).comp (rowDraw_law (level_eq hj)).measurable
    · simp only [hj, ↓reduceDIte]
      exact measurable_const
  · by_cases hj : n + 2 ≤ j
    · simp only [hj, ↓reduceDIte]
      exact (rowDraw_law (level_eq hj)).integrable_comp_of_integrable (hGi _)
    · simp only [hj, ↓reduceDIte]
      exact integrable_const 0
  · by_cases hj : n + 2 ≤ j
    · filter_upwards [hcount j hj] with ω hω
      simp only [hj, ↓reduceDIte, Pi.zero_apply]
      exact (hcount0 _).trans hω
    · exact Filter.Eventually.of_forall fun ω => by simp [hj]
  · have hall : ∀ᵐ ω ∂gaussLaw, ∀ j, ∀ hj : n + 2 ≤ j,
        (∑ i, if |2 - (|(dilationLin_isSymmetric (gaussLin (n + 1) (j - (n + 2) + 1)
          (drawOf (level_eq hj) (ω j)))).eigenvalues rfl i|)| ≤ (ρ + δ) / 2
          then (1 : ℝ) else 0) ≤ Gf (j - (n + 2)) (rowDraw (level_eq hj) ω) := by
      rw [ae_all_iff]
      intro j
      by_cases hj : n + 2 ≤ j
      · filter_upwards [hcount j hj] with ω hω hj'
        exact hω
      · exact Filter.Eventually.of_forall fun ω hj' => absurd hj' hj
    filter_upwards [hall] with ω hω
    refine Filter.eventually_atTop.2 ⟨n + 2, fun j hj => ?_⟩
    simp only [hj, ↓reduceDIte]
    refine (level_bridge_eq (level_eq hj) (pole j) (ω j) hρ
      (by linarith : ρ < (ρ + δ) / 2) (by linarith)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h2 : (0 : ℝ) < 2 * 2 ^ j := by positivity
    have := div_le_div_of_nonneg_right (hω j hj) h2.le
    linarith
  · refine Filter.eventually_atTop.2 ⟨n + 2, fun j hj => ?_⟩
    simp only [hj, ↓reduceDIte]
    have e := rowDraw_law (level_eq hj) (j := j)
    have hm := integral_map e.measurable.aemeasurable (f := Gf (j - (n + 2)))
      (by rw [e.map_eq]; exact (hGi _).aestronglyMeasurable)
    rw [e.map_eq] at hm
    change ∫ ω, Gf (j - (n + 2)) (rowDraw (level_eq hj) ω) ∂gaussLaw ≤ _
    rw [← hm]
    refine (hGint _).trans ?_
    have hM : (2 : ℝ) ^ (j - (n + 2) + 2) * ((2 ^ (n + 1) - 1 : ℕ) : ℝ) ≤ 2 * 2 ^ j := by
      have h1 : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by
        have : 2 ^ (n + 1) - 1 ≤ 2 ^ (n + 1) := Nat.sub_le _ _
        exact_mod_cast this
      have h2 : (2 : ℝ) ^ (j - (n + 2) + 2) * 2 ^ (n + 1) = 2 * 2 ^ j := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      calc _ ≤ (2 : ℝ) ^ (j - (n + 2) + 2) * 2 ^ (n + 1) := by gcongr
        _ = _ := h2
    have hc : 0 ≤ 4 * δ * Real.sqrt (2 ^ (n + 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
    have t1 := mul_le_mul_of_nonneg_left hM hc
    have t2 : (2 : ℝ) ^ (j - (n + 2) + 2) * ((2 ^ (n + 1) - 1 : ℕ) : ℝ) / 2 ^ (n + 1) / 2 ≤
        2 * 2 ^ j / 2 ^ (n + 1) / 2 := by gcongr
    linarith

/-- The limiting law gives mass zero to four, and its tail above four is the moment-series mass
up to `23 · 4⁻ⁿ`. -/
theorem gauss_tail :
    (limitingLaw : Measure ℝ) {4} = 0 ∧
    ∀ n, |(limitingLaw : Measure ℝ).real (Set.Ioi 4) - momentMass moments n| ≤
      23 * (1 / 4 : ℝ) ^ n :=
  coupled_tail gaussDir_law gauss_coupled

/-- The limiting law gives mass at most `7 r^(2/3)` to the eigenvalues `x` whose square root
lies within `r` of `2`. -/
theorem gauss_window (r : ℝ) (hr : 0 < r) :
    (limitingLaw : Measure ℝ).real {x | |2 - Real.sqrt x| ≤ r} ≤ 7 * r ^ (2 / 3 : ℝ) :=
  coupled_window gaussDir_law gauss_coupled r hr

/-- The limiting law satisfies the edge window bound `Window`. -/
theorem gauss_window_law : Window (limitingLaw : Measure ℝ) := fun r hr _ =>
  (gauss_window r hr).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- For every family of uniform unit vectors on one probability space, the fraction of Gram
eigenvalues above four converges almost surely to the tail mass of the limiting law above four. -/
theorem sphere_tail_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (v n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, Tendsto (fun n => (gramLaw (unitOperand n (v n x)) : Measure ℝ).real (Set.Ioi 4))
      atTop (𝓝 ((limitingLaw : Measure ℝ).real (Set.Ioi 4))) :=
  (empirical_limit v law).mono fun _ hw => gauss_window_law.strictTailLimit hw

end GramLimit
end
