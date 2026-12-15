/- SPDX-License-Identifier: Apache-2.0 -/
import GramExactMoments

open MeasureTheory Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.AllOrders

noncomputable section

abbrev law : Measure ℝ := limitingLaw
def mass : ℝ := law.real (Set.Ioi 4)
def flag : ℝ → ℝ := (Set.Ioi (4 : ℝ)).indicator 1

private theorem weighted (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    23 * t^16 * x^7 ≤ 7 * x^23 + 16 * t^23 := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (show (0 : ℝ) ≤ 7/23 by norm_num) (show (0 : ℝ) ≤ 16/23 by norm_num)
    (pow_nonneg hx 23) (pow_nonneg ht 23) (by norm_num)
  rw [← Real.rpow_natCast_mul hx, ← Real.rpow_natCast_mul ht,
    show ((23 : ℕ) : ℝ) * (7/23) = (7 : ℕ) by norm_num,
    show ((23 : ℕ) : ℝ) * (16/23) = (16 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast] at h
  linarith

/-- Eliminate the scale in Young's inequality without dividing by a possibly zero mass. -/
theorem holder23 {p w M : ℝ} (hw : 0 < w) (hm : 0 < M)
    (bound : ∀ t : ℝ, 0 ≤ t → 23 * t^16 * w ≤ 7 * M + 16 * t^23 * p) :
    w^23 ≤ M^7 * p^16 := by
  let t : ℝ := (M / w) ^ (((16 : ℕ) : ℝ)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have eq : t^16 * w = M := by
    unfold t
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide), div_mul_cancel₀ _ hw.ne']
  have b := bound t ht.le
  rw [mul_assoc 23, eq] at b
  have hw' : w ≤ t^7 * p := by
    apply le_of_mul_le_mul_left _ (pow_pos ht 16)
    rw [eq, ← mul_assoc, ← pow_add]
    norm_num
    linarith
  calc
    w^23 = w^7 * w^16 := by ring
    _ ≤ w^7 * (t^7 * p)^16 := by gcongr
    _ = (t^16 * w)^7 * p^16 := by ring
    _ = _ := by rw [eq]

def cubic (a b c d x : ℝ) := a + b*x + c*x^2 + d*x^3
def localize (a b c d x : ℝ) := (x-4) * cubic a b c d x ^ 2

def value (a b c d : ℝ) : ℝ :=
    -4*a^2 + (a^2-8*a*b) + 2*(2*a*b-4*(b^2+2*a*c)) +
    5*(b^2+2*a*c-4*(2*a*d+2*b*c)) +
    2216/155*(2*a*d+2*b*c-4*(c^2+2*b*d)) +
    87970/1953*(c^2+2*b*d-8*c*d) +
    63332348/413385*(2*c*d-4*d^2) + 5019681961/9035415*d^2

private theorem evaluate (a b c d : ℝ) :
    Integrable (localize a b c d) law ∧
    ∫ x, localize a b c d x ∂law = value a b c d := by
  have hi : ∀ i : ℕ, Integrable (fun x : ℝ => x^i) law := represents.finite
  have hm : ∀ i : ℕ, (∫ x : ℝ, x^i ∂law) = moments i := represents.moment
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7⟩ := exact_moments
  have e : localize a b c d = fun x : ℝ =>
    (-4*a^2)*x^0 + (a^2-8*a*b)*x^1 + (2*a*b-4*(b^2+2*a*c))*x^2 +
    (b^2+2*a*c-4*(2*a*d+2*b*c))*x^3 + (2*a*d+2*b*c-4*(c^2+2*b*d))*x^4 +
    (c^2+2*b*d-8*c*d)*x^5 + (2*c*d-4*d^2)*x^6 + d^2*x^7 := by
    funext x
    unfold localize cubic
    ring
  rw [e]
  have term (i : ℕ) (r : ℝ) : Integrable (fun x : ℝ => r*x^i) law := (hi i).const_mul r
  have plus {f g : ℝ → ℝ} (u : Integrable f law) (v : Integrable g law) :
      Integrable (fun x => f x + g x) law := u.add v
  constructor
  · repeat' first | apply plus | apply term
  · repeat' rw [integral_add (by repeat' first | apply plus | apply term) (term _ _)]
    simp only [integral_const_mul, hm, m0,m1,m2,m3,m4,m5,m6,m7]
    unfold value
    ring

/-- The flag is strict at four. The remaining cost uses one factorial moment. -/
theorem dual_bound (a b c d k A B : ℝ) (n : ℕ)
    (hk : 0 ≤ k) (hb : 0 ≤ B)
    (upper : ∀ x > (4 : ℝ), k * localize a b c d x ≤ A + B*x^n) :
    k * value a b c d ≤ A * mass + B * n.factorial := by
  obtain ⟨hi,he⟩ := evaluate a b c d
  have hflag : Integrable flag law :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hf : (∫ x, flag x ∂law) = mass := integral_indicator_one measurableSet_Ioi
  have hn : Integrable (fun x : ℝ => x^n) law := represents.finite n
  have bound : (∫ x : ℝ, x^n ∂law) ≤ n.factorial :=
    (represents.moment n).trans_le (Pairing.factorial_bound n)
  have h : (∫ x, k * localize a b c d x ∂law) ≤
      ∫ x, A * flag x + B*x^n ∂law := by
    apply integral_mono_ae (hi.const_mul k) ((hflag.const_mul A).add (hn.const_mul B))
    filter_upwards [show ∀ᵐ x ∂law, 0 ≤ x from represents.support] with x hx
    by_cases h : 4 < x
    · simpa [flag, Set.indicator_of_mem (Set.mem_Ioi.mpr h)] using upper x h
    · have h' : x ∉ Set.Ioi (4 : ℝ) := h
      simp only [Pi.add_apply, flag, Set.indicator_of_notMem h', mul_zero, zero_add]
      exact (mul_nonpos_of_nonneg_of_nonpos hk
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h))
          (sq_nonneg (cubic a b c d x)))).trans (mul_nonneg hb (pow_nonneg hx n))
  rw [integral_add (hflag.const_mul A) (hn.const_mul B), integral_const_mul,
    integral_const_mul, integral_const_mul, hf, he] at h
  exact h.trans (by gcongr)

def witness : ℝ := 70165648240862176031 / 20121935026386959325

theorem holder_certificate :
    witness^23 ≤ (Nat.factorial 23 : ℝ)^7 * mass^16 := by
  apply holder23 (by norm_num [witness]) (by positivity)
  intro t ht
  let a : ℝ := -12118769228/8589885241455
  let b : ℝ := 30088480418/18472871487
  let c : ℝ := -2626249724/879660547
  rw [show witness = value a b c 1 by norm_num [witness, value, a, b, c], add_comm]
  apply dual_bound _ _ _ _ _ _ _ 23 (by positivity) (by norm_num)
  intro x hx
  have hx0 : 0 < x := by linarith
  have hq : 0 ≤ cubic a b c 1 x ∧ cubic a b c 1 x ≤ x^3 := by
    obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hx.le
    constructor
    · unfold cubic a b c
      ring_nf
      positivity
    · rw [← sub_nonneg]
      unfold cubic a b c
      ring_nf
      positivity
  have h : localize a b c 1 x ≤ x^7 := by
    unfold localize
    calc
      _ ≤ x * (x^3)^2 := by gcongr <;> linarith [hq.1,hq.2]
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 23 * t^16)).trans
  linarith [weighted x t hx0.le ht]

theorem holder_fraction : 94256750181272081 / 10^26 < mass := by
  by_contra! h
  have hm : 0 ≤ mass := measureReal_nonneg
  have b : witness^23 ≤ (Nat.factorial 23 : ℝ)^7 * (94256750181272081 / 10^26)^16 :=
    holder_certificate.trans (by gcongr)
  norm_num [witness, Nat.factorial] at b

theorem holder_grid_ceiling :
    witness^23 < (Nat.factorial 23 : ℝ)^7 * (94256750181272082 / 10^26)^16 := by
  norm_num [witness, Nat.factorial]

#print axioms holder_certificate
#print axioms holder_fraction

end
end CayleyDickson.Tower.Projection.AllOrders
