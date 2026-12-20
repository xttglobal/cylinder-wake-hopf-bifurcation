import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order

/-!
# Localizing the crossing in physical coordinates

The fractions below are the exact binary64 values in Hopf's `tools/closing.py`.
The bounds on the normalized perturbation are inputs, as in `notes/assembly.md`.
-/

namespace Karman.Wake

noncomputable section

def LC : ℝ := (6604810328515543 / 281474976710656 : ℚ)
def T0 : ℝ := (5764607523034235 / 4611686018427387904 : ℚ)
def NU : ℂ :=
  ⟨(7397882243320479 / 73786976294838206464 : ℚ), (2408431464955237 / 281474976710656 : ℚ)⟩
def SLOPE : ℂ :=
  ⟨(7003450502771907 / 72057594037927936 : ℚ), (39755187940641 / 1125899906842624 : ℚ)⟩

/-- Physical reference eigenvalue for the normalized affine pencil. -/
def refMu (l : ℝ) : ℂ := ((NU + SLOPE * ((l : ℂ) - LC)) * (l : ℂ)) / LC

private def coord (x u l e : ℝ) := x + u * (l - LC) + T0 * e

private theorem coordinates {l : ℝ} {z t : ℂ}
    (he : z = refMu l + (l : ℂ) / LC * T0 * t) :
    z.re = l / LC * coord NU.re SLOPE.re l t.re ∧
    z.im = l / LC * coord NU.im SLOPE.im l t.im := by
  rw [he, refMu, mul_div_assoc, mul_comm _ ((l : ℂ) / LC), mul_assoc _ (T0 : ℂ) t,
    ← mul_add, ← Complex.ofReal_div, ← Complex.ofReal_sub]
  simp only [coord, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_mul_ofReal,
    Complex.im_mul_ofReal, Complex.add_re, Complex.add_im, and_self]

private theorem scales :
    0 < LC ∧ 0 < T0 ∧ 0 < SLOPE.re ∧ 0 < SLOPE.im ∧
    0 < (23.463916 : ℝ) ∧ (23.463916 : ℝ) < 23.464021 := by
  simp only [LC, T0, SLOPE, ← Rat.cast_ofScientific (K := ℝ), Rat.cast_pos, Rat.cast_lt]
  decide +kernel

private theorem coord_lt {x u a b e f : ℝ} (hu : 0 < u) (hab : a ≤ b) (hef : e < f) :
    coord x u a e < coord x u b f :=
  add_lt_add_of_le_of_lt
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hab LC) hu.le))
    (mul_lt_mul_of_pos_left hef scales.2.1)

private theorem real_bounds :
    coord NU.re SLOPE.re 23.463916 0.00402 < 0 ∧
    0 < coord NU.re SLOPE.re 23.464021 (-0.00402) ∧
    coord NU.re SLOPE.re 23.4639607 0.000597 < 0 ∧
    0 < coord NU.re SLOPE.re 23.4639762 (-0.000597) := by
  simp only [coord, NU, SLOPE, LC, T0, ← Rat.cast_ofScientific (K := ℝ),
    ← Rat.cast_neg (α := ℝ), ← Rat.cast_sub (α := ℝ), ← Rat.cast_mul (α := ℝ),
    ← Rat.cast_add (α := ℝ), Rat.cast_lt_zero, Rat.cast_pos]
  decide +kernel

private theorem frequency_bounds :
    0 < coord NU.im SLOPE.im 23.4639607 (-0.000597) ∧
    8.5560509 < 23.4639607 / LC * coord NU.im SLOPE.im 23.4639607 (-0.000597) ∧
    23.4639762 / LC * coord NU.im SLOPE.im 23.4639762 0.000597 < 8.5560587 := by
  simp only [coord, NU, SLOPE, LC, T0, ← Rat.cast_ofScientific (K := ℝ),
    ← Rat.cast_neg (α := ℝ), ← Rat.cast_sub (α := ℝ), ← Rat.cast_mul (α := ℝ),
    ← Rat.cast_add (α := ℝ), ← Rat.cast_div (α := ℝ), Rat.cast_lt, Rat.cast_pos]
  decide +kernel

/-- A zero of the real part in the coarse bracket satisfies the tight parameter
and frequency bounds. Cancel the common scale before bounding the parameter. -/
theorem localize_zero {l : ℝ} {z t : ℂ} (hl : l ∈ Set.Ioo 23.463916 23.464021)
    (hz : z.re = 0) (ht : ‖t‖ < 0.000597)
    (he : z = refMu l + (l : ℂ) / LC * T0 * t) :
    l ∈ Set.Ioo 23.4639607 23.4639762 ∧ z.im ∈ Set.Ioo 8.5560509 8.5560587 := by
  obtain ⟨hc, _, hu, hv, hp, _⟩ := scales
  obtain ⟨hr, hi⟩ := coordinates he
  have hs := div_pos (hp.trans hl.1) hc
  have hzero := (mul_eq_zero.mp (hr.symm.trans hz)).resolve_left hs.ne'
  obtain ⟨_, _, ha, hb⟩ := real_bounds
  obtain ⟨hrl, hru⟩ := abs_lt.mp ((Complex.abs_re_le_norm t).trans_lt ht)
  have ha' : 23.4639607 < l := by
    apply lt_of_not_ge
    intro h
    exact ((coord_lt hu h hru).trans ha).ne hzero
  have hb' : l < 23.4639762 := by
    apply lt_of_not_ge
    intro h
    exact (hb.trans (coord_lt hu h hrl)).ne' hzero
  obtain ⟨hpos, hlo, hhi⟩ := frequency_bounds
  obtain ⟨hil, hiu⟩ := abs_lt.mp ((Complex.abs_im_le_norm t).trans_lt ht)
  have hlow := coord_lt (x := NU.im) hv ha'.le hil
  have hhigh := coord_lt (x := NU.im) hv hb'.le hiu
  refine ⟨⟨ha', hb'⟩, ?_⟩
  rw [hi]
  exact ⟨hlo.trans (mul_lt_mul_of_pos' (div_lt_div_of_pos_right ha' hc) hlow hpos hs),
    (mul_lt_mul_of_pos (div_lt_div_of_pos_right hb' hc) hhigh hs
      ((hpos.trans hlow).trans hhigh)).trans hhi⟩

/-- The coarse perturbation bound forces opposite signs at the two endpoints. -/
theorem localize_signs {μ : ℝ → ℂ}
    (he : ∀ l ∈ Set.Icc (23.463916 : ℝ) 23.464021, ∃ t : ℂ, ‖t‖ < 0.00402 ∧
       μ l = refMu l + (l : ℂ) / LC * T0 * t) :
    (μ 23.463916).re < 0 ∧ 0 < (μ 23.464021).re := by
  obtain ⟨hc, _, hu, _, hp, hab⟩ := scales
  obtain ⟨t, ht, et⟩ := he _ (Set.left_mem_Icc.mpr hab.le)
  obtain ⟨s, hs, es⟩ := he _ (Set.right_mem_Icc.mpr hab.le)
  obtain ⟨ha, hb, _⟩ := real_bounds
  have ht' := (abs_lt.mp ((Complex.abs_re_le_norm t).trans_lt ht)).2
  have hs' := (abs_lt.mp ((Complex.abs_re_le_norm s).trans_lt hs)).1
  rw [(coordinates et).1, (coordinates es).1]
  exact ⟨mul_neg_of_pos_of_neg (div_pos hp hc) ((coord_lt hu le_rfl ht').trans ha),
    mul_pos (div_pos (hp.trans hab) hc) (hb.trans (coord_lt hu le_rfl hs'))⟩

/-- Nearest binary64 to the parameter scale .04. -/
def H0 : ℝ := (5764607523034235 / 144115188075855872 : ℚ)

def scaled (l : ℝ) := (l - LC) / H0

private theorem window_constants :
    0 < H0 ∧ 0 < (23.4608:ℝ) ∧
    -0.106 < scaled 23.4608 ∧ scaled 23.4671 < 0.106 ∧
    -0.028 < scaled 23.463916 ∧ scaled 23.464021 < 0.028 ∧
    0 < coord NU.im SLOPE.im 23.4608 (-1.0) ∧
    8.5561 - 0.00251 < coord NU.im SLOPE.im 23.4608 (-1.0) ∧
    coord NU.im SLOPE.im 23.4671 1.0 < 8.5561 + 0.00251 := by
  simp only [scaled, H0, coord, NU, SLOPE, LC, T0, ← Rat.cast_ofScientific (K := ℝ),
    ← Rat.cast_neg (α := ℝ), ← Rat.cast_sub (α := ℝ), ← Rat.cast_mul (α := ℝ),
    ← Rat.cast_add (α := ℝ), ← Rat.cast_div (α := ℝ), Rat.cast_lt, Rat.cast_pos]
  decide +kernel

private theorem scaled_mono : Monotone scaled :=
  fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h _) window_constants.1.le

theorem scaled_on_J {l : ℝ} (hl : l ∈ Set.Icc (23.4608:ℝ) 23.4671) :
    |scaled l| < 0.106 := by
  obtain ⟨_,_,h,k,_⟩ := window_constants
  exact abs_lt.mpr ⟨h.trans_le (scaled_mono hl.1), (scaled_mono hl.2).trans_lt k⟩

theorem scaled_on_inner {l : ℝ} (hl : l ∈ Set.Icc (23.463916:ℝ) 23.464021) :
    |scaled l| < 0.028 := by
  obtain ⟨_,_,_,_,h,k,_⟩ := window_constants
  exact abs_lt.mpr ⟨h.trans_le (scaled_mono hl.1), (scaled_mono hl.2).trans_lt k⟩

/-- Even the full unit trial disc is in the harmonic exclusion band. -/
theorem frequency_band {l : ℝ} {z t : ℂ} (hl : l ∈ Set.Icc (23.4608:ℝ) 23.4671)
    (ht : ‖t‖ < 1) (he : z = refMu l + (l : ℂ) / LC * T0 * t) :
    0 < z.im ∧ |LC / l * z.im - 8.5561| < 0.00251 := by
  obtain ⟨_,h,_,_,_,_,ha,hb,hc⟩ := window_constants
  have hp := h.trans_le hl.1
  have hi : |t.im| < 1.0 := (Complex.abs_im_le_norm _).trans_lt (ht.trans_le (by norm_num))
  obtain ⟨hlow,hhi⟩ := abs_lt.mp hi
  have a := coord_lt (x := NU.im) scales.2.2.2.1 hl.1 hlow
  have b := coord_lt (x := NU.im) scales.2.2.2.1 hl.2 hhi
  rw [(coordinates he).2, ← mul_assoc, div_mul_div_cancel₀ hp.ne', div_self scales.1.ne', one_mul]
  refine ⟨mul_pos (div_pos hp scales.1) (ha.trans a), abs_sub_lt_iff.mpr ⟨?_,?_⟩⟩
  · exact sub_lt_iff_lt_add'.mpr (b.trans hc)
  · exact sub_lt_comm.mp (hb.trans a)

/-- Restrict the same scalar comparison twice, preserving the actual complex zero. -/
theorem restrict_twice {l : ℝ} {t : ℂ} (hl : l ∈ Set.Icc (23.463916:ℝ) 23.464021)
    (R : ℝ → ℝ → ℝ) (hR : R 0.031 (R 0.106 0.068) < 0.00402)
    (ht : ‖t‖ < 0.068)
    (hr : ∀ S D, |scaled l| ≤ S → ‖t‖ ≤ D → ‖t‖ ≤ R S D) :
    ‖t‖ < 0.00402 := by
  have hs := scaled_on_inner hl
  have a := hr 0.106 0.068 (hs.le.trans (by norm_num)) ht.le
  exact (hr 0.031 _ (hs.le.trans (by norm_num)) a).trans_lt hR

#print axioms scaled_on_J
#print axioms scaled_on_inner
#print axioms frequency_band
#print axioms restrict_twice

#print axioms localize_zero
#print axioms localize_signs

end

end Karman.Wake
