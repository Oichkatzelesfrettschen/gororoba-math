/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoUnique

/-!
# Contact of the neutral throat mode with the selected exterior columns

At an interior stiffness `C` in `(thresholdLo, thresholdHi)` with `μ = √(6 + (C - 4)² / 64)`,
the analytic projection coefficients `A, B` of the selected exterior columns from
`moving_window` satisfy `A(C, 0).2 = 0`, `A(C, 0).1 ≠ 0`, `B(C, 0).2 ≠ 0`, and
`3 * A(C, 0).1 * B(C, 0).2 / 2 = 2 * μ`.
-/

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
open Physical
noncomputable section

/-- Analytic throat-projection coefficients `A, B` realizing the eventual transport
of `ProjectedPair` on `[b, a]` near `(C, 0)`. -/
def ProjectedCoefficients (C ε : ℂ) (H G : ℂ × ℂ → Bidisk) (a b : ℝ)
    (y v u w : ℂ × ℂ → ℂ) (A B : ℂ × ℂ → ℂ × ℂ) : Prop :=
  AnalyticAt ℂ A (C, 0) ∧ AnalyticAt ℂ B (C, 0) ∧
    ∀ᶠ p in 𝓝 (C, (0 : ℂ)),
      let f := throatMode (3 / 2) ε (H p)
      let g := throatMode (-(3 / 2)) ε (G p)
      let col := fun (c : ℂ × ℂ) (j l : ℂ) =>
        ∃ Y V : ℝ → ℂ, Y a = j ∧ V a = l ∧
          (∀ k : ℂ, p.2 = 3 * k ^ 2 → ∀ x ∈ Icc b a, HasDerivAt Y (V x) x ∧
            HasDerivAt V (radialPotential p.1 0 k x * Y x) x) ∧
          c.1 * f b + c.2 * g b = Y b ∧ c.1 * deriv f b + c.2 * deriv g b = V b
      (throatFactor ε (H p) 0 = 1 ∧ throatFactor ε (G p) 0 = 1 ∧
        f b * deriv g b - deriv f b * g b = 3 / 2) ∧
      col (A p) (y p) (v p) ∧ col (B p) (u p) (w p) ∧
        3 / 2 * ((A p).1 * (B p).2 - (A p).2 * (B p).1) =
          y p * w p - v p * u p

private theorem throatFactor_analytic (ε : ℂ) (H : Bidisk) :
    AnalyticAt ℂ (throatFactor ε H) 0 := by
  have p : AnalyticAt ℂ (fun x : ℂ => (2 / ε * x, (0 : ℂ))) 0 :=
    (analyticAt_const.mul analyticAt_id).prod analyticAt_const
  have a : AnalyticAt ℂ readSeries (2 / ε * 0, 0) := by
    rw [mul_zero]
    exact read_analytic
  exact analyticAt_const.add (((ContinuousLinearMap.apply ℂ ℂ H).analyticAt _).comp
    (a.comp (f := fun x : ℂ => (2 / ε * x, (0 : ℂ))) p))

/-- Unconditional contact of the neutral throat mode with the selected exterior columns. -/
theorem neutral_exterior_contact :
    ∃ C ∈ Ioo thresholdLo thresholdHi, ∃ μ : ℝ,
      2 < μ ∧ μ < 5 / 2 ∧ μ ^ 2 = 6 + (C - 4) ^ 2 / 64 ∧
      ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ∃ u H D G E : Bidisk,
        PhysicalSeries C ρ u ∧ ColumnAt (2 * μ) u H D ∧ ColumnAt (-(2 * μ)) u G E ∧
        SelectedColumn (2 * μ) C ρ H D ∧ SelectedColumn (-(2 * μ)) C ρ G E ∧
        ∃ m n : ℂ → ℂ, ∃ h d g e : ℂ → Bidisk,
          m C = μ ∧ n C = -(μ : ℂ) ∧ h C = H ∧ d C = D ∧ g C = G ∧ e C = E ∧
          (∀ᶠ c in 𝓝 (C : ℂ), m c = -n c ∧ m c ^ 2 = indexSquare c ∧
            (∃ v, PhysicalSeries c ρ v ∧ ColumnAt (2 * m c) v (h c) (d c)) ∧
            (∃ v, PhysicalSeries c ρ v ∧ ColumnAt (2 * n c) v (g c) (e c))) ∧
          ∀ᶠ a : ℝ in atTop,
            let L := translatedMode ρ n g e
            let U := translatedMode ρ m h d
            let y := fun p => L (p, a)
            let v := fun p => deriv (fun x => L (p, x)) a
            let z := fun p => U (p, a)
            let w := fun p => deriv (fun x => U (p, x)) a
            ∃ ε : ℂ, ε ≠ 0 ∧ ∃ Ht Gt : ℂ × ℂ → Bidisk,
              ∀ᶠ b : ℝ in 𝓝[>] 0, ∃ A B : ℂ × ℂ → ℂ × ℂ,
                ProjectedCoefficients C ε Ht Gt a b y v z w A B ∧
                (A (C, 0)).2 = 0 ∧ (A (C, 0)).1 ≠ 0 ∧ (B (C, 0)).2 ≠ 0 ∧
                3 * (A (C, 0)).1 * (B (C, 0)).2 / 2 = 2 * μ := by
  obtain ⟨C, hc, neutral⟩ := neutral_solution_exists
  have lo := threshold_window.1.trans hc.1.le
  have hi := hc.2.le.trans threshold_window.2.2
  let μ : ℝ := Real.sqrt (6 + (C - 4) ^ 2 / 64)
  have eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64 := Real.sq_sqrt (by positivity)
  have hm : 2 < μ := by
    have hn : 0 ≤ μ := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (C - 4)]
  have gap (n : ℤ) : (n : ℂ) + 2 * μ ≠ 0 := by
    have h : 1 / 20 ≤ ‖(n : ℂ) + 2 * μ‖ := neutral_gap lo hi eq (by norm_num) n
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h)
  have upper : μ < 5 / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  refine ⟨C, hc, μ, hm, upper, eq, ?_⟩
  filter_upwards [self_mem_nhdsWithin, moving_window lo hi hm eq] with ρ hr data
  have nz : ρ ≠ (0 : ℂ) := hr
  obtain ⟨u, H, D, G, E, _, _, _, _, hu, hp, hn, posCol, negCol, _⟩ := data
  obtain ⟨m, n, h, d, g, e, mc, nc, hc', dc, gc, ec, family, proj⟩ :=
    physical_projection eq gap hu hp hn posCol negCol
  have hnp := neutral_projection hm eq nz gap hu hp hn posCol negCol neutral
  refine ⟨u, H, D, G, E, hu, hp, hn, posCol, negCol,
    m, n, h, d, g, e, mc, nc, hc', dc, gc, ec, family, ?_⟩
  filter_upwards [proj, hnp] with a pr hnp_a
  have hp_a := pr.1
  let L := translatedMode ρ n g e
  let U := translatedMode ρ m h d
  let L₀ := fun x => energyMode ρ (-(μ : ℂ)) 0 x G E
  let U₀ := fun x => energyMode ρ μ 0 x H D
  let y := fun p => L (p, a)
  let v := fun p => deriv (fun x => L (p, x)) a
  let z := fun p => U (p, a)
  let w := fun p => deriv (fun x => U (p, x)) a
  have hy : y (C, 0) = L₀ ((a : ℂ) - physicalShift C) := by
    simp [y, L, L₀, translatedMode, nc, gc, ec]
  have hz : z (C, 0) = U₀ ((a : ℂ) - physicalShift C) := by
    simp [z, U, U₀, translatedMode, mc, hc', dc]
  have hv : v (C, 0) = deriv L₀ ((a : ℂ) - physicalShift C) := by
    have hfun : (fun x : ℂ => L ((C, 0), x)) = fun x => L₀ (x - physicalShift C) := by
      funext x
      simp [L, L₀, translatedMode, nc, gc, ec]
    simp only [v, hfun, deriv_comp_sub_const]
  have hw : w (C, 0) = deriv U₀ ((a : ℂ) - physicalShift C) := by
    have hfun : (fun x : ℂ => U ((C, 0), x)) = fun x => U₀ (x - physicalShift C) := by
      funext x
      simp [U, U₀, translatedMode, mc, hc', dc]
    simp only [w, hfun, deriv_comp_sub_const]
  obtain ⟨ε, hε, Ht, Gt, _, _, hbasis, hproj_b⟩ := hp_a
  have hQ : AnalyticAt ℂ (throatFactor ε (Ht (C, 0))) 0 :=
    throatFactor_analytic ε (Ht (C, 0))
  have hQ0 : throatFactor ε (Ht (C, 0)) 0 = 1 := by
    obtain ⟨_, _, _, _, _, _, _, hev⟩ := hproj_b.exists
    exact hev.self_of_nhds.1.1
  have hode : ∀ᶠ x : ℝ in 𝓝[>] 0,
      HasDerivAt (deriv (throatMode (3 / 2) ε (Ht (C, 0))))
        (radialPotential C 0 0 x * throatMode (3 / 2) ε (Ht (C, 0)) x) (x : ℂ) := by
    filter_upwards [hproj_b] with x hx
    exact (hbasis.self_of_nhds 0 (by norm_num) x hx.2.1).2.2.1
  have heq := compact_mode_eq_throat (Ioo_subset_Icc_self hc) hQ hQ0 hode
  refine ⟨ε, hε, Ht, Gt, ?_⟩
  filter_upwards [hproj_b, hnp_a, heq] with b ⟨_, _, A, B, hA, hB, hev⟩ hnp_b hf_b
  obtain ⟨⟨_, _, hwronsk⟩, ⟨Y, V, hYa, hVa, hodeYV, hYb, hVb⟩, _, hdet⟩ := hev.self_of_nhds
  obtain ⟨hf0, hdf0⟩ := hf_b
  have hres := hnp_b Y V (throatMode (-(3 / 2)) ε (Gt (C, 0)) b)
    (deriv (throatMode (-(3 / 2)) ε (Gt (C, 0))) b)
    (A (C, 0)).1 (A (C, 0)).2 (B (C, 0)).1 (B (C, 0)).2
    (hYa.trans hy) (hVa.trans hv) (hodeYV 0 (by norm_num))
    (by rw [hf0, hdf0]; exact hwronsk)
    (by rw [hf0]; exact hYb)
    (by rw [hdf0]; exact hVb)
    (by
      rw [hYa, hVa]
      exact hdet.trans (congrArg₂ (· - ·) (congrArg (_ * ·) hw) (congrArg (_ * ·) hz)))
  exact ⟨A, B, ⟨hA, hB, hev⟩, hres⟩

end
end GororobaMath.Cataldo
