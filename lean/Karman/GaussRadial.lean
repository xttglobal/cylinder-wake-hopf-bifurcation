import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Radial integration of the downstream Gaussian and its reflected unit collar. -/

open MeasureTheory

namespace Karman.Wake

/-- Retain the reciprocal radius from the angular and amplitude bounds before
integrating the downstream exponential. -/
theorem gauss_radial {l T : ℝ} (hl : 0 < l) (ht : 1599 ≤ T)
    (f : ℝ → ℝ) (hf : ∀ s : ℝ, 0 < s →
      f s ≤ Real.sqrt (Real.pi^3 / (1.5*l)) / (T+s) * Real.exp (-(3*l/4)*s)) :
    (∫ s in Set.Ioi (0:ℝ), f s) ≤ Real.sqrt (Real.pi^3 / (1.5*l)) * (4/(3*l*1599)) := by
  by_cases hi : IntegrableOn f (Set.Ioi 0)
  · have ha : -(3*l/4) < 0 := neg_neg_of_pos (by positivity)
    calc
      (∫ s in Set.Ioi (0:ℝ), f s) ≤
          ∫ s in Set.Ioi (0:ℝ), Real.sqrt (Real.pi^3 / (1.5*l)) / 1599 *
            Real.exp (-(3*l/4)*s) := by
        refine setIntegral_mono_on hi ((integrableOn_exp_mul_Ioi ha 0).const_mul _)
          measurableSet_Ioi ?_
        intro s hs
        apply (hf s hs).trans
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num)
            (ht.trans (le_add_of_nonneg_right (Set.mem_Ioi.mp hs).le)))
          (Real.exp_pos _).le
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero,
          neg_div_neg_eq, one_div, inv_div, div_mul_div_comm, mul_comm (1599:ℝ),
          mul_div_assoc]
  · rw [integral_undef hi]
    positivity

#print axioms gauss_radial

/-- On the reflected collar the full angular estimate applies over a unit interval. -/
theorem gauss_collar {l : ℝ} (hl : 0 < l)
    (f : ℝ → ℝ) (hf : ∀ r ∈ Set.Ioc (1599:ℝ) 1600,
      f r ≤ Real.sqrt (Real.pi^3 / (3*l)) / (3200-r)) :
    (∫ r in Set.Ioc (1599:ℝ) 1600, f r) ≤ Real.sqrt (Real.pi^3 / (3*l)) / 1599 := by
  have hc : 0 < Real.sqrt (Real.pi^3 / (3*l)) := Real.sqrt_pos.mpr (by positivity)
  by_cases hi : IntegrableOn f (Set.Ioc 1599 1600)
  · calc
      (∫ r in Set.Ioc (1599:ℝ) 1600, f r) ≤
          ∫ _ in Set.Ioc (1599:ℝ) 1600, Real.sqrt (Real.pi^3 / (3*l)) / 1599 := by
        refine setIntegral_mono_on hi (integrableOn_const measure_Ioc_lt_top.ne)
          measurableSet_Ioc ?_
        intro r hr
        exact (hf r hr).trans (div_le_div_of_nonneg_left hc.le (by norm_num)
          (by linarith [hr.2]))
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
        norm_num
  · rw [integral_undef hi]
    exact div_nonneg hc.le (by norm_num)

#print axioms gauss_collar

end Karman.Wake
