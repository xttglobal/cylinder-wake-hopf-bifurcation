import Karman.IncRoot

/-! The steady contribution to a changed scalar coordinate in `incscalar.py`. -/

namespace Karman.Wake

noncomputable def changedRate : ℝ := 23.49*4.2e-9*0.000265*2*incRoot 2*(1.631*40)

theorem steady_coord (g e : ℝ) (he : 0 ≤ e) (he' : e ≤ 0.0026)
    (hg : |g| ≤ 23.49*4.2e-9*0.000265*2*Real.sqrt 2*(1.631*40)*e) :
    |g| ≤ changedRate*0.0026 := by
  have ha : (0 : ℝ) ≤ 23.49*4.2e-9*0.000265*2 := by norm_num
  have hb : (0 : ℝ) ≤ 1.631*40 := by norm_num
  have hr : 0 ≤ incRoot 2 := (Real.sqrt_nonneg _).trans (sqrt_incRoot 2)
  unfold changedRate
  exact hg.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_incRoot 2) ha) hb)
    he' he (mul_nonneg (mul_nonneg ha hr) hb))

#print axioms steady_coord

end Karman.Wake
