/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramOrdered
public import GororobaMath.CayleyDickson.GramExtremum
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Convex comparison on a finite spectral grid

Each adjacent pair of knots contributes its secant slope times the change
in clipped mass. Strict convexity detects every interior clip deficit. -/

@[expose] public section
open Finset Matrix CayleyDickson CayleyDickson.Tower
namespace GramClip
noncomputable section

private def cut (t v : ℝ) := min v t
private def sec (f : ℝ → ℝ) (a b : ℝ) := (f b - f a) / (b - a)

private theorem grid (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (S : Finset ℝ) (u : ℝ)
    (agree : ∀ f g, (∀ v ∈ S, f v = g v) → L f = L g)
    (bounds : ∀ v ∈ S, v ∈ Set.Icc 0 u) (hz : 0 ∈ S) (hu : u ∈ S)
    (const : ∀ c, L (fun _ => c) = 0) (mass : L id = 0)
    (clips : ∀ t, 0 < t → L (cut t) ≤ 0) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Icc 0 u) f) :
    0 ≤ L f ∧ (StrictConvexOn ℝ (Set.Icc 0 u) f → L f = 0 → ∀ g, L g = 0) ∧
      ((∀ t, 0 < t → L (cut t) = 0) → ∀ g, L g = 0) := by
  let R (g : ℝ → ℝ) (a b : ℝ) := L (g ∘ cut a) - sec g a b * L (cut a)
  have step (a b : ℝ) (hab : a < b) (adj : ∀ v ∈ S, v ≤ a ∨ b ≤ v) (g : ℝ → ℝ) :
      L (g ∘ cut b) = R g a b + sec g a b * L (cut b) := by
    have he := agree (g ∘ cut b) (g ∘ cut a + sec g a b • (cut b - cut a)) (by
      intro v hv
      simp only [Pi.add_apply, Function.comp_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cut]
      rcases adj v hv with h|h
      · rw [min_eq_left h, min_eq_left (h.trans hab.le), sub_self, mul_zero, add_zero]
      · rw [min_eq_right h, min_eq_right (hab.le.trans h)]
        unfold sec
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), add_sub_cancel])
    rw [he, _root_.map_add, _root_.map_smul, _root_.map_sub, smul_eq_mul]
    unfold R
    ring
  have prev (b : ℝ) (hb : 0 < b) :
      ∃ a ∈ S, a < b ∧ ∀ v ∈ S, v ≤ a ∨ b ≤ v := by
    let T := S.filter (· < b)
    have hn : T.Nonempty := ⟨0, mem_filter.mpr ⟨hz, hb⟩⟩
    obtain ⟨ha, lt⟩ := mem_filter.mp (max'_mem T hn)
    exact ⟨_, ha, lt, fun v hv => or_iff_not_imp_right.mpr fun h =>
      le_max' T v (mem_filter.mpr ⟨hv, lt_of_not_ge h⟩)⟩
  have base (g : ℝ → ℝ) : L (g ∘ cut 0) = 0 :=
    (agree _ (fun _ => g 0) fun v hv => congrArg g (min_eq_right (bounds v hv).1)).trans (const _)
  have zero : L (cut 0) = 0 := base id
  have aux (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
      0 ≤ R f a b ∧ (StrictConvexOn ℝ (Set.Icc 0 u) f → R f a b = 0 → ∀ g, R g a b = 0) ∧
      ((∀ t, 0 < t → L (cut t) = 0) → ∀ g, R g a b = 0) := by
    induction a using WellFounded.induction
        (measure (fun x : ℝ => (S.filter (· < x)).card)).wf generalizing b with
    | h a ih =>
      rcases (bounds a ha).1.eq_or_lt with h|h
      · subst a
        simp [R, base, zero]
      obtain ⟨c, hc, hca, adj⟩ := prev a h
      have smaller : (S.filter (· < c)).card < (S.filter (· < a)).card := by
        apply card_lt_card
        refine ⟨fun v hv => ?_, fun rev => ?_⟩
        · obtain ⟨hv, hv'⟩ := mem_filter.mp hv
          exact mem_filter.mpr ⟨hv, hv'.trans hca⟩
        · exact lt_irrefl c (mem_filter.mp (rev (mem_filter.mpr ⟨hc, hca⟩))).2
      obtain ⟨pos, strict, flat⟩ := ih c smaller a hc ha hca
      have recu (g) : R g a b = R g c a + (sec g a b - sec g c a) * (-L (cut a)) := by
        change L (g ∘ cut a) - _ = _
        rw [step c a hca adj]
        ring
      have mono : sec f c a ≤ sec f a b :=
        hf.slope_mono_adjacent (bounds c hc) (bounds b hb) hca hab
      have sign := neg_nonneg.mpr (clips a h)
      refine ⟨by rw [recu]; exact add_nonneg pos (mul_nonneg (sub_nonneg.mpr mono) sign), ?_, ?_⟩
      · intro hs he g
        have inc : sec f c a < sec f a b :=
          hs.slope_strict_mono_adjacent (bounds c hc) (bounds b hb) hca hab
        rw [recu] at he
        have z : -L (cut a) = 0 := Eq.symm <| sign.eq_or_lt.resolve_right fun hp =>
          (add_pos_of_nonneg_of_pos pos (mul_pos (sub_pos.mpr inc) hp)).ne' he
        rw [z, mul_zero, add_zero] at he
        rw [recu, strict hs he, z, mul_zero, add_zero]
      · intro ht g
        rw [recu, flat ht, ht a h, neg_zero, mul_zero, add_zero]
  have top (g : ℝ → ℝ) : L g = L (g ∘ cut u) :=
    agree _ _ fun v hv => congrArg g (min_eq_left (bounds v hv).2).symm
  rcases (bounds u hu).1.eq_or_lt with h|h
  · subst u
    have z (g) := (top g).trans (base g)
    exact ⟨(z f).ge, fun _ _ => z, fun _ => z⟩
  obtain ⟨a, ha, hab, adj⟩ := prev u h
  have endpt (g) : L g = R g a u := by
    have m : L (cut u) = 0 := (top id).symm.trans mass
    rw [top g, step a u hab adj, m, mul_zero, add_zero]
  obtain ⟨pos, strict, flat⟩ := aux a u ha hu hab
  exact ⟨(endpt f).symm ▸ pos, fun hs he g =>
    (endpt g).trans (strict hs ((endpt f).symm.trans he) g),
    fun ht g => (endpt g).trans (flat ht g)⟩

/-- The zero block contributes its multiplicity times the intercept. -/
def modelSum (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (2 ^ (n + 3) - 8 - 4 * (n : ℝ)) * f 0 + 8 * f 1 +
    4 * ∑ j ∈ range n, f (2 ^ (j + 1))

def spectralSum {n : ℕ} (a : Tower ℝ n) (f : ℝ → ℝ) : ℝ :=
  ∑ i, f ((gram_isHermitian a).eigenvalues i)

private theorem compareGrid (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 (2 ^ n)) f) :
    spectralSum a f ≤ modelSum n f ∧
    (StrictConvexOn ℝ (Set.Icc 0 (2 ^ n)) f → spectralSum a f = modelSum n f →
      12 * (gram a * gram a).trace = (2 ^ (n + 3) : ℝ) ^ 2 + 32) ∧
    (12 * (gram a * gram a).trace = (2 ^ (n + 3) : ℝ) ^ 2 + 32 →
      ∀ g, spectralSum a g = modelSum n g) := by
  classical
  let ev := (gram_isHermitian a).eigenvalues
  let u : ℝ := 2 ^ n
  let dy (j : ℕ) : ℝ := 2 ^ (j + 1)
  let S := insert 0 (insert 1 (insert u ((range n).image dy ∪ univ.image ev)))
  let L : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => modelSum n g - spectralSum a g
      map_add' := by
        intros
        simp only [modelSum, spectralSum, Pi.add_apply, sum_add_distrib]
        ring
      map_smul' := by
        intros
        simp only [modelSum, spectralSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← mul_sum]
        ring }
  have agree (g h : ℝ → ℝ) (eq : ∀ v ∈ S, g v = h v) : L g = L h := by
    have e (i) : g (ev i) = h (ev i) := eq _ (by simp [S])
    have d (j) (hj : j ∈ range n) : g (dy j) = h (dy j) :=
      eq _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem dy hj)))))
    change modelSum n g - ∑ i, g (ev i) = modelSum n h - ∑ i, h (ev i)
    unfold modelSum
    rw [eq 0 (by simp [S]), eq 1 (by simp [S]), sum_congr rfl d,
      sum_congr rfl (fun i _ => e i)]
  have one : 1 ≤ u := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ps : (Tower.gram a).PosSemidef := by
    unfold Tower.gram
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have bounds (v) (hv : v ∈ S) : v ∈ Set.Icc 0 u := by
    simp only [S, mem_insert, mem_union, mem_image, mem_range] at hv
    rcases hv with rfl|rfl|rfl|⟨j,hj,rfl⟩|⟨i,_,rfl⟩
    · exact ⟨le_rfl, zero_le_one.trans one⟩
    · exact ⟨zero_le_one, one⟩
    · exact ⟨zero_le_one.trans one, le_rfl⟩
    · exact ⟨by unfold dy; positivity, pow_le_pow_right₀ (by norm_num) hj⟩
    · refine ⟨ps.eigenvalues_nonneg i, ?_⟩
      have h := subset_bound n a ha {i} (2 ^ n) (by positivity)
      have hc := cutoff 0 n
      simp only [Nat.zero_add, Nat.cast_zero, mul_zero, add_zero] at hc
      rw [hc, pow_add] at h
      simp only [sum_singleton, card_singleton, Nat.cast_one, one_mul] at h
      unfold ev u
      linarith only [h]
  have const (c : ℝ) : L (fun _ => c) = 0 := by
    change modelSum n _ - spectralSum a _ = 0
    simp [modelSum, spectralSum, card_bitVec]
    ring
  have mass : L id = 0 := by
    have tr := (gram_isHermitian a).trace_eq_sum_eigenvalues
    rw [show (gram a).trace = 2  ^  (n + 3) * dot _ a a from trace_transpose_mul_toMatrix_mulLeft a,
      ha, mul_one] at tr
    have ms : modelSum n id = 2 ^ (n + 3) := by
      simp only [modelSum, id_eq, mul_zero, zero_add, mul_one]
      clear * - n
      induction n with
      | zero => norm_num
      | succ k ih =>
        rw [sum_range_succ, pow_add _ (k + 1) 3, pow_succ]
        rw [pow_add] at ih
        linarith
    exact sub_eq_zero.mpr (ms.trans (by simpa [spectralSum] using tr))
  have clip (t : ℝ) (ht : 0 < t) :
      L (cut t) = model n t - clipped (gram a) (gram_isHermitian a) t := by
    change modelSum n (cut t) - spectralSum a (cut t) = _
    simp only [modelSum, cut, min_eq_left ht.le, mul_zero, zero_add, model, spectralSum, clipped]
  have neg (t) (ht : 0 < t) : L (cut t) ≤ 0 := by
    have hh := all_levels n t ht.le a
    rw [ha, mul_one, mul_one] at hh
    rw [clip t ht]
    exact sub_nonpos.mpr hh
  obtain ⟨pos, strict, flat⟩ := grid L S u agree bounds (by simp [S]) (by simp [S])
    const mass neg f hf
  refine ⟨sub_nonneg.mp pos, fun hs he => (quartic n a ha).2.mpr ?_, fun he g => ?_⟩
  · intro t ht
    exact (sub_eq_zero.mp ((clip t ht).symm.trans
      (strict hs (sub_eq_zero.mpr he.symm) (cut t)))).symm
  · exact (sub_eq_zero.mp (flat (fun t ht => (clip t ht).trans
      (sub_eq_zero.mpr (((quartic n a ha).2.mp he) t ht).symm)) g)).symm

/-- Convexity on the closed spectral interval suffices at every level. -/
theorem convex_trace (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 (2 ^ n)) f) :
    spectralSum a f ≤ modelSum n f :=
  (compareGrid n a ha f hf).1

/-- A quartic maximizer agrees with the comparison spectrum on every test function. -/
theorem quartic_sums (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1)
    (he : 12 * (gram a * gram a).trace = (2 ^ (n + 3) : ℝ) ^ 2 + 32) :
    ∀ g, spectralSum a g = modelSum n g :=
  (compareGrid n a ha id (convexOn_id (convex_Icc _ _))).2.2 he

theorem strict_convex_eq (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1)
    (f : ℝ → ℝ) (hf : StrictConvexOn ℝ (Set.Icc 0 (2 ^ n)) f) :
    spectralSum a f = modelSum n f ↔
      12 * (gram a * gram a).trace = (2 ^ (n + 3) : ℝ) ^ 2 + 32 :=
  ⟨(compareGrid n a ha f hf.convexOn).2.1 hf, fun he => quartic_sums n a ha he f⟩

/-- A single unit operand realizes the comparison distribution. -/
theorem common_witness (n : ℕ) :
    ∃ a : Tower ℝ (n + 3), dot _ a a = 1 ∧ ∀ f, spectralSum a f = modelSum n f := by
  obtain ⟨a, ha, he⟩ := (GramExtremum.maximum n).1
  exact ⟨a, ha, quartic_sums n a ha (by linarith only [he])⟩

/-- A descending enumeration records every spectral value with its multiplicity. -/
def descending (d : ℕ) (x : ℕ → ℝ) (F : (ℝ → ℝ) → ℝ) : Prop :=
  Antitone x ∧ ∀ g, (∑ i ∈ range d, g (x i)) = F g
/-- Sorting the negated spectrum and repeating its last value gives a global
antitone extension even when the last entry is positive. -/
theorem descending_spectrum (k : ℕ) (a : Tower ℝ k) :
    ∃ x, descending (2 ^ k) x (spectralSum a) := by
  let d := 2 ^ k
  have hd : 0 < d := by unfold d; positivity
  let e : Fin d ≃ BitVec k := (Fintype.equivFinOfCardEq (card_bitVec k)).symm
  let y (i : Fin d) := (gram_isHermitian a).eigenvalues (e i)
  let z (i : Fin d) := -y i
  let idx (i : ℕ) : Fin d := ⟨min i (d - 1), by omega⟩
  refine ⟨fun i => y (Tuple.sort z (idx i)), ?_, ?_⟩
  · intro i j hij
    have h : idx i ≤ idx j := Fin.mk_le_mk.mpr (min_le_min_right _ hij)
    exact neg_le_neg_iff.mp (Tuple.monotone_sort z h)
  · intro g
    rw [← Fin.sum_univ_eq_sum_range]
    have hi (i : Fin d) : idx i.val = i := Fin.ext (min_eq_left (by omega))
    simp_rw [hi]
    exact (Equiv.sum_comp (Tuple.sort z) (fun i => g (y i))).trans
      (e.sum_comp (fun i => g ((gram_isHermitian a).eigenvalues i)))

theorem descending_model (n : ℕ) :
    ∃ b, descending (2 ^ (n + 3)) b (modelSum n) := by
  obtain ⟨a, _, ha⟩ := common_witness n
  obtain ⟨b, hb, eq⟩ := descending_spectrum _ a
  exact ⟨b, hb, fun g => (eq g).trans (ha g)⟩


/-- Squared distance between descending spectra costs at most the square deficit.
The sums stop before the dimension. The last prefix uses the antitone extension. -/
theorem spectral_distance (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1)
    (x b : ℕ → ℝ) (hx : descending (2 ^ (n + 3)) x (spectralSum a))
    (hb : descending (2 ^ (n + 3)) b (modelSum n)) :
    (∑ i ∈ range (2 ^ (n + 3)), (b i - x i) ^ 2) ≤
      modelSum n (fun v => v ^ 2) - spectralSum a (fun v => v ^ 2) := by
  let d : ℕ := 2 ^ (n + 3)
  let P (y : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, y i
  have major (k : ℕ) (hk : k ≤ d) : P x k ≤ P b k := by
    let t := b k
    let g (v : ℝ) := max (v - t) 0
    have conv : ConvexOn ℝ (Set.Icc 0 (2 ^ n)) g :=
      ((convexOn_id (convex_Icc _ _)).sub (concaveOn_const t (convex_Icc _ _))).sup
        (convexOn_const 0 (convex_Icc _ _))
    have h := convex_trace n a ha g conv
    rw [← hx.2 g, ← hb.2 g] at h
    have left : (∑ i ∈ range k, (x i - t)) ≤ ∑ i ∈ range d, g (x i) :=
      (sum_le_sum (fun i _ => le_max_left (x i - t) 0)).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => le_max_right _ _)
    have right : (∑ i ∈ range d, g (b i)) = ∑ i ∈ range k, (b i - t) := by
      refine (sum_subset (range_mono hk) ?_).symm.trans (sum_congr rfl ?_)
      · intro i _ hi
        exact max_eq_right (sub_nonpos.mpr (hb.1 (le_of_not_gt (mt mem_range.mpr hi))))
      · intro i hi
        exact max_eq_left (sub_nonneg.mpr (hb.1 (mem_range.mp hi).le))
    have hh := (left.trans h).trans_eq right
    rw [sum_sub_distrib, sum_sub_distrib] at hh
    unfold P
    linarith only [hh]
  have mass : P x d = P b d := by
    have linear (g : ℝ → ℝ) (hg : ConvexOn ℝ (Set.Icc 0 (2 ^ n)) g) :=
      (hx.2 g).trans_le ((convex_trace n a ha g hg).trans_eq (hb.2 g).symm)
    refine le_antisymm (major d le_rfl) ?_
    have h := linear (fun v => -v) ((concaveOn_id (convex_Icc _ _)).neg)
    simpa [P, d] using h
  have gap (k) (hk : k ≤ d) :
      (∑ i ∈ range k, (b i - x i) ^ 2) + 2 * x k * (P b k - P x k) ≤
        (∑ i ∈ range k, b i ^ 2) - ∑ i ∈ range k, x i ^ 2 := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      have h := mul_nonneg (sub_nonneg.mpr (hx.1 (Nat.le_succ k)))
        (sub_nonneg.mpr (major _ hk))
      specialize ih (Nat.le_of_succ_le hk)
      simp only [P, sum_range_succ] at h ih ⊢
      linarith only [h, ih]
  have h := gap d le_rfl
  rw [mass, sub_self, mul_zero, add_zero] at h
  rw [← hb.2, ← hx.2]
  exact h

end
end GramClip
