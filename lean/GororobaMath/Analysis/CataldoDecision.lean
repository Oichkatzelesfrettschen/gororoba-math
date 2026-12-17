/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoRun

@[expose] public section
namespace GororobaMath.Cataldo.Fixed
def widen (a : Box) : Box := ⟨a.lo - 2^136, a.hi + 2^136⟩

def signedBox (p q : Params) (σ : ℤ) : Box :=
  let a := widen (run p 119).v
  let b := widen (run p 119).m
  let c := widen (run q 119).v
  let d := widen (run q 119).m
  (Box.ofInt σ).mul (((a.mul ((q.s.mul c).add d)).add (((p.s.mul a).add b).mul c)).neg)

def accepts (p q : Params) (σ : ℤ) : Bool :=
  (run p 119).ok && (run q 119).ok && decide (0 < (signedBox p q σ).lo)

private theorem Covers.widen {b : Box} {x y : ℝ} (hb : Covers b x)
    (h : |y - x| ≤ (2 ^ 136 : ℝ) / (scale : ℝ)) :
    Covers (widen b) y := by
  have hs : (0 : ℝ) < (scale : ℝ) := scale_pos
  have h1 : -(2 ^ 136 : ℝ) ≤ (y - x) * (scale : ℝ) ∧
      (y - x) * (scale : ℝ) ≤ (2 ^ 136 : ℝ) := by
    rw [← abs_le, abs_mul, abs_of_pos hs]
    exact (le_div_iff₀ hs).mp h
  constructor
  · change ((b.lo - 2 ^ 136 : ℤ) : ℝ) ≤ y * (scale : ℝ)
    push_cast
    linarith [hb.1, h1.1]
  · change y * (scale : ℝ) ≤ ((b.hi + 2 ^ 136 : ℤ) : ℝ)
    push_cast
    linarith [hb.2, h1.2]

private theorem value_tail_le :
    4 * (2 / 3 : ℝ) ^ (119 + 1) * 3 ≤ (2 ^ 136 : ℝ) / (scale : ℝ) := by
  unfold scale
  norm_num

private theorem moment_tail_le :
    4 * (2 / 3 : ℝ) ^ (119 + 1) * (6 + ((119 : ℝ) + 1) * 3) ≤
      (2 ^ 136 : ℝ) / (scale : ℝ) := by
  unfold scale
  norm_num

private theorem coeff_bound {p : Params} {A B D E r s : ℝ}
    (hp : Inputs p A B D E r s) (hs : s = -1 / 4 ∨ 2 < s)
    (hok : (run p 119).ok = true) :
    ∀ k < 24, |(poleWalk A B D E r s k).coeff| * (3 / 4 : ℝ) ^ k ≤ 4 := by
  intro k hk
  have hokk : (run p k).ok = true := earlier_ok hok k (by omega)
  have henc := hp.encloses k hokk
  have hst : (prefixWalk A B D E r s k).state = poleWalk A B D E r s k := by
    rw [prefix_walk_exact A B D E r hs k]
  have hx : Covers (run p k).x (poleWalk A B D E r s k).coeff := hst ▸ henc.x
  have hsb := small_bounds hk hokk
  have hlo : (-4 : ℝ) * (scale : ℝ) ≤ ((run p k).x.lo : ℝ) := by exact_mod_cast hsb.1
  have hhi : ((run p k).x.hi : ℝ) ≤ 4 * (scale : ℝ) := by exact_mod_cast hsb.2
  have habs : |(poleWalk A B D E r s k).coeff| ≤ 4 := abs_le.mpr
    ⟨by nlinarith [scale_pos, hlo, hx.1], by nlinarith [scale_pos, hhi, hx.2]⟩
  have hpow : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    |(poleWalk A B D E r s k).coeff| * (3 / 4 : ℝ) ^ k ≤ 4 * 1 :=
      mul_le_mul habs hpow (by positivity) (by norm_num)
    _ = 4 := mul_one 4

theorem accepts_sound {p q : Params} {A B D E r s F G H I t u : ℝ} {σ : ℤ}
    (l : Inputs p A B D E r s) (h : Inputs q F G H I t u)
    (hs : s = -1 / 4 ∨ 2 < s) (hu : u = -1 / 4 ∨ 2 < u)
    (good : accepts p q σ = true) :
    StreamedTest A B D E r s F G H I t u σ := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨hokp, hokq⟩, hpos⟩ := good
  refine ⟨4, 4, 119, coeff_bound l hs hokp, coeff_bound h hu hokq, ?_⟩
  intro _ _ a b c d hab hcd
  have hencp := l.encloses 119 hokp
  have hencq := h.encloses 119 hokq
  have ha : Covers (widen (run p 119).v) a :=
    hencp.v.widen (le_trans hab.1 value_tail_le)
  have hb : Covers (widen (run p 119).m) b :=
    hencp.m.widen (le_trans hab.2 moment_tail_le)
  have hc : Covers (widen (run q 119).v) c :=
    hencq.v.widen (le_trans hcd.1 value_tail_le)
  have hd : Covers (widen (run q 119).m) d :=
    hencq.m.widen (le_trans hcd.2 moment_tail_le)
  have hbox : Covers (signedBox p q σ)
      ((σ : ℝ) * (-(a * (u * c + d) + (s * a + b) * c))) :=
    (Covers.ofInt σ).mul (((ha.mul ((h.exponent.mul hc).add hd)).add
      (((l.exponent.mul ha).add hb).mul hc)).neg)
  exact hbox.pos hpos
end GororobaMath.Cataldo.Fixed
