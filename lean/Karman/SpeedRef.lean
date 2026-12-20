import Karman.Localization
import Karman.Statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! # Physical speed of the reference eigenvalue and perturbation bounds -/

namespace Karman.Wake

noncomputable section

/-- Differentiate both the affine pencil and its physical scale. -/
def refSpeed (l : ℝ) : ℂ :=
  (NU + SLOPE * ((2 : ℂ) * l - LC)) / LC

theorem ref_deriv (l : ℝ) : HasDerivAt refMu (refSpeed l) l := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 l := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := l))
  have hp := ((h.sub_const (LC : ℂ)).const_mul SLOPE).const_add NU
  have hd := (hp.mul h).div_const (LC : ℂ)
  simp only [mul_one] at hd
  rw [refSpeed, two_mul, add_sub_assoc, mul_add, add_left_comm NU]
  exact hd

private def component (x u l : ℝ) := (x + u * (l + l - LC)) / LC

private theorem speed_components (l : ℝ) :
    (refSpeed l).re = component NU.re SLOPE.re l ∧
    (refSpeed l).im = component NU.im SLOPE.im l := by
  rw [refSpeed, two_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]
  simp only [component, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re,
    Complex.add_im, Complex.re_mul_ofReal, Complex.im_mul_ofReal, and_self]

private theorem scales_pos : 0 < LC ∧ 0 < SLOPE.re ∧ 0 < SLOPE.im := by
  simp only [LC, SLOPE, Rat.cast_pos]
  decide +kernel

private theorem component_mono {x u : ℝ} (hu : 0 < u) : Monotone (component x u) :=
  fun _ _ hab => div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (add_le_add hab hab) LC) hu.le)) scales_pos.1.le

private theorem endpoints :
    0.007 < component NU.re SLOPE.re 23.4608 - 0.089496 ∧
    0.09567 < component NU.re SLOPE.re 23.4639607 - 0.001509 ∧
    component NU.re SLOPE.re 23.4639762 + 0.001509 < 0.09870 ∧
    0.39844 < component NU.im SLOPE.im 23.4639607 - 0.001509 ∧
    component NU.im SLOPE.im 23.4639762 + 0.001509 < 0.40147 := by
  simp only [component, NU, SLOPE, LC, ← Rat.cast_ofScientific (K := ℝ),
    ← Rat.cast_add (α := ℝ), ← Rat.cast_sub (α := ℝ), ← Rat.cast_mul (α := ℝ),
    ← Rat.cast_div (α := ℝ), Rat.cast_lt]
  decide +kernel

/-- On the whole search interval even the coarse error preserves transversality. -/
theorem positive_speed {l : ℝ} {v : ℂ} (hl : l ∈ J) (h : ‖v - refSpeed l‖ < 0.089496) :
    0.007 < v.re := by
  have hr := (Complex.abs_re_le_norm _).trans_lt h
  rw [Complex.sub_re, (speed_components l).1] at hr
  exact endpoints.1.trans ((sub_le_sub_right (component_mono scales_pos.2.1 hl.1) _).trans_lt
    (sub_lt_of_abs_sub_lt_left hr))

/-- At the localized crossing the refined error controls both components of the speed. -/
theorem tight_speed {l : ℝ} {v : ℂ} (hl : l ∈ Set.Ioo 23.4639607 23.4639762)
    (h : ‖v - refSpeed l‖ < 0.001509) :
    v.re ∈ Set.Ioo 0.09567 0.09870 ∧ v.im ∈ Set.Ioo 0.39844 0.40147 := by
  have hr := (Complex.abs_re_le_norm _).trans_lt h
  have hi := (Complex.abs_im_le_norm _).trans_lt h
  rw [Complex.sub_re, (speed_components l).1] at hr
  rw [Complex.sub_im, (speed_components l).2] at hi
  have bound {x u y a b : ℝ} (hu : 0 < u) (he : |y - component x u l| < 0.001509)
      (ha : a < component x u 23.4639607 - 0.001509)
      (hb : component x u 23.4639762 + 0.001509 < b) : y ∈ Set.Ioo a b :=
    ⟨ha.trans ((sub_le_sub_right (component_mono hu hl.1.le) _).trans_lt
        (sub_lt_of_abs_sub_lt_left he)),
      (sub_lt_iff_lt_add'.mp (abs_sub_lt_iff.mp he).1).trans
        ((add_le_add (component_mono hu hl.2.le) le_rfl).trans_lt hb)⟩
  obtain ⟨_, ra, rb, ia, ib⟩ := endpoints
  exact ⟨bound scales_pos.2.1 hr ra rb, bound scales_pos.2.2 hi ia ib⟩

#print axioms ref_deriv
#print axioms positive_speed
#print axioms tight_speed

end

end Karman.Wake
