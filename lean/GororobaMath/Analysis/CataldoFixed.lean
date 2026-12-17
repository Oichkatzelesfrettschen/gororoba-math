/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoHistory

@[expose] public section
namespace GororobaMath.Cataldo.Fixed

structure Box where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def scale : ℤ := 2 ^ 192

def Covers (b : Box) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * (scale : ℝ) ∧ x * (scale : ℝ) ≤ (b.hi : ℝ)

theorem scale_pos_int : (0 : ℤ) < scale := by
  unfold scale
  positivity

theorem scale_pos : (0 : ℝ) < (scale : ℝ) := by
  exact_mod_cast scale_pos_int

def divFloor (z : ℤ) : ℤ := z / scale

def divCeil (z : ℤ) : ℤ := -((-z) / scale)

theorem divFloor_mul_le (z : ℤ) : divFloor z * scale ≤ z := by
  exact Int.ediv_mul_le z scale_pos_int.ne'

theorem le_divCeil_mul (z : ℤ) : z ≤ divCeil z * scale := by
  unfold divCeil
  have h := divFloor_mul_le (-z)
  unfold divFloor at h
  linarith

def Box.ofInt (n : ℤ) : Box :=
  ⟨n * scale, n * scale⟩

def Box.add (a b : Box) : Box :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def Box.neg (a : Box) : Box :=
  ⟨-a.hi, -a.lo⟩

def Box.sub (a b : Box) : Box :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

def Box.mul (a b : Box) : Box :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨divFloor (min (min p1 p2) (min p3 p4)),
   divCeil (max (max p1 p2) (max p3 p4))⟩

theorem Covers.ofInt (n : ℤ) : Covers (Box.ofInt n) (n : ℝ) := by
  constructor <;> simp [Box.ofInt]

theorem Covers.add {a b : Box} {x y : ℝ} (ha : Covers a x) (hb : Covers b y) :
    Covers (a.add b) (x + y) := by
  constructor
  · change ((a.lo + b.lo : ℤ) : ℝ) ≤ (x + y) * (scale : ℝ)
    push_cast
    linarith [ha.1, hb.1]
  · change (x + y) * (scale : ℝ) ≤ ((a.hi + b.hi : ℤ) : ℝ)
    push_cast
    linarith [ha.2, hb.2]

theorem Covers.neg {a : Box} {x : ℝ} (ha : Covers a x) :
    Covers a.neg (-x) := by
  constructor
  · change ((-a.hi : ℤ) : ℝ) ≤ (-x) * (scale : ℝ)
    push_cast
    linarith [ha.2]
  · change (-x) * (scale : ℝ) ≤ ((-a.lo : ℤ) : ℝ)
    push_cast
    linarith [ha.1]

theorem Covers.sub {a b : Box} {x y : ℝ} (ha : Covers a x) (hb : Covers b y) :
    Covers (a.sub b) (x - y) := by
  constructor
  · change ((a.lo - b.hi : ℤ) : ℝ) ≤ (x - y) * (scale : ℝ)
    push_cast
    linarith [ha.1, hb.2]
  · change (x - y) * (scale : ℝ) ≤ ((a.hi - b.lo : ℤ) : ℝ)
    push_cast
    linarith [ha.2, hb.1]

theorem Covers.pos {a : Box} {x : ℝ} (ha : Covers a x) (hlo : 0 < a.lo) :
    0 < x := by
  have hloR : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hlo
  nlinarith [ha.1, scale_pos]

private theorem mul_ge_min4 {a1 a2 b1 b2 x y : ℝ}
    (ha1 : a1 ≤ x) (ha2 : x ≤ a2) (hb1 : b1 ≤ y) (hb2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · have hxy : a1 * y ≤ x * y := mul_le_mul_of_nonneg_right ha1 hy
    rcases le_total 0 a1 with ha | ha
    · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
        (le_trans (mul_le_mul_of_nonneg_left hb1 ha) hxy)
    · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _))
        (le_trans (mul_le_mul_of_nonpos_left hb2 ha) hxy)
  · have hxy : a2 * y ≤ x * y := mul_le_mul_of_nonpos_right ha2 hy
    rcases le_total 0 a2 with ha | ha
    · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
        (le_trans (mul_le_mul_of_nonneg_left hb1 ha) hxy)
    · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
        (le_trans (mul_le_mul_of_nonpos_left hb2 ha) hxy)

private theorem mul_le_max4 {a1 a2 b1 b2 x y : ℝ}
    (ha1 : a1 ≤ x) (ha2 : x ≤ a2) (hb1 : b1 ≤ y) (hb2 : y ≤ b2) :
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  rcases le_total 0 y with hy | hy
  · have hxy : x * y ≤ a2 * y := mul_le_mul_of_nonneg_right ha2 hy
    rcases le_total 0 a2 with ha | ha
    · exact le_trans hxy (le_trans (mul_le_mul_of_nonneg_left hb2 ha)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans hxy (le_trans (mul_le_mul_of_nonpos_left hb1 ha)
        (le_trans (le_max_left _ _) (le_max_right _ _)))
  · have hxy : x * y ≤ a1 * y := mul_le_mul_of_nonpos_right ha1 hy
    rcases le_total 0 a1 with ha | ha
    · exact le_trans hxy (le_trans (mul_le_mul_of_nonneg_left hb2 ha)
        (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact le_trans hxy (le_trans (mul_le_mul_of_nonpos_left hb1 ha)
        (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem Covers.mul {a b : Box} {x y : ℝ} (ha : Covers a x) (hb : Covers b y) :
    Covers (a.mul b) (x * y) := by
  have hlo_int : (a.mul b).lo * scale ≤
      min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) :=
    divFloor_mul_le _
  have hhi_int :
      max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) ≤
      (a.mul b).hi * scale :=
    le_divCeil_mul _
  have hlo_cast : ((a.mul b).lo : ℝ) * (scale : ℝ) ≤
      min (min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) := by
    exact_mod_cast hlo_int
  have hhi_cast :
      max (max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) ≤
      ((a.mul b).hi : ℝ) * (scale : ℝ) := by
    exact_mod_cast hhi_int
  have hmin :
      min (min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) ≤
      (x * (scale : ℝ)) * (y * (scale : ℝ)) :=
    mul_ge_min4 ha.1 ha.2 hb.1 hb.2
  have hmax :
      (x * (scale : ℝ)) * (y * (scale : ℝ)) ≤
      max (max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) :=
    mul_le_max4 ha.1 ha.2 hb.1 hb.2
  have hprod :
      (x * (scale : ℝ)) * (y * (scale : ℝ)) = ((x * y) * (scale : ℝ)) * (scale : ℝ) := by
    ring
  constructor
  · nlinarith [scale_pos, hlo_cast, hmin, hprod]
  · nlinarith [scale_pos, hhi_cast, hmax, hprod]

theorem Covers.inv_pos {a r : Box} {x : ℝ} (ha : Covers a x)
    (ha_pos : 0 < a.lo) (hr_lo : 0 < r.lo) (hr_hi : 0 < r.hi)
    (hlo : r.lo * a.hi ≤ scale * scale) (hhi : scale * scale ≤ r.hi * a.lo) :
    Covers r x⁻¹ := by
  have hx : 0 < x := ha.pos ha_pos
  have hxs : 0 < x * (scale : ℝ) := mul_pos hx scale_pos
  have hr_loR : (0 : ℝ) < (r.lo : ℝ) := by exact_mod_cast hr_lo
  have hr_hiR : (0 : ℝ) < (r.hi : ℝ) := by exact_mod_cast hr_hi
  have hloR : (r.lo : ℝ) * (a.hi : ℝ) ≤ (scale : ℝ) * (scale : ℝ) := by exact_mod_cast hlo
  have hhiR : (scale : ℝ) * (scale : ℝ) ≤ (r.hi : ℝ) * (a.lo : ℝ) := by exact_mod_cast hhi
  have hkey : (x⁻¹ * (scale : ℝ)) * (x * (scale : ℝ)) = (scale : ℝ) * (scale : ℝ) := by
    field_simp [ne_of_gt hx]
  constructor
  · have h1 : (r.lo : ℝ) * (x * (scale : ℝ)) ≤ (r.lo : ℝ) * (a.hi : ℝ) :=
      mul_le_mul_of_nonneg_left ha.2 (le_of_lt hr_loR)
    nlinarith [hxs, h1, hloR, hkey]
  · have h2 : (r.hi : ℝ) * (a.lo : ℝ) ≤ (r.hi : ℝ) * (x * (scale : ℝ)) :=
      mul_le_mul_of_nonneg_left ha.1 (le_of_lt hr_hiR)
    nlinarith [hxs, h2, hhiR, hkey]

theorem Covers.inv_neg {a r : Box} {x : ℝ} (ha : Covers a x)
    (ha_neg : a.hi < 0) (hr_lo : r.lo < 0) (hr_hi : r.hi < 0)
    (hlo : scale * scale ≤ r.lo * a.hi) (hhi : r.hi * a.lo ≤ scale * scale) :
    Covers r x⁻¹ := by
  have ha_negR : (a.hi : ℝ) < 0 := by exact_mod_cast ha_neg
  have hxs : x * (scale : ℝ) < 0 := lt_of_le_of_lt ha.2 ha_negR
  have hx : x < 0 := by nlinarith [scale_pos, hxs]
  have hr_loR : (r.lo : ℝ) < 0 := by exact_mod_cast hr_lo
  have hr_hiR : (r.hi : ℝ) < 0 := by exact_mod_cast hr_hi
  have hloR : (scale : ℝ) * (scale : ℝ) ≤ (r.lo : ℝ) * (a.hi : ℝ) := by exact_mod_cast hlo
  have hhiR : (r.hi : ℝ) * (a.lo : ℝ) ≤ (scale : ℝ) * (scale : ℝ) := by exact_mod_cast hhi
  have hkey : (x⁻¹ * (scale : ℝ)) * (x * (scale : ℝ)) = (scale : ℝ) * (scale : ℝ) := by
    field_simp [ne_of_lt hx]
  constructor
  · have h1 : (r.lo : ℝ) * (a.hi : ℝ) ≤ (r.lo : ℝ) * (x * (scale : ℝ)) :=
      mul_le_mul_of_nonpos_left ha.2 (le_of_lt hr_loR)
    nlinarith [hxs, h1, hloR, hkey]
  · have h2 : (r.hi : ℝ) * (x * (scale : ℝ)) ≤ (r.hi : ℝ) * (a.lo : ℝ) :=
      mul_le_mul_of_nonpos_left ha.1 (le_of_lt hr_hiR)
    nlinarith [hxs, h2, hhiR, hkey]

theorem Covers.inv {a r : Box} {x : ℝ} (ha : Covers a x)
    (hcert :
      (0 < a.lo ∧ 0 < r.lo ∧ 0 < r.hi ∧
        r.lo * a.hi ≤ scale * scale ∧ scale * scale ≤ r.hi * a.lo) ∨
      (a.hi < 0 ∧ r.lo < 0 ∧ r.hi < 0 ∧
        scale * scale ≤ r.lo * a.hi ∧ r.hi * a.lo ≤ scale * scale)) :
    Covers r x⁻¹ := by
  rcases hcert with ⟨ha_pos, hr_lo, hr_hi, hlo, hhi⟩ | ⟨ha_neg, hr_lo, hr_hi, hlo, hhi⟩
  · exact ha.inv_pos ha_pos hr_lo hr_hi hlo hhi
  · exact ha.inv_neg ha_neg hr_lo hr_hi hlo hhi

end GororobaMath.Cataldo.Fixed
