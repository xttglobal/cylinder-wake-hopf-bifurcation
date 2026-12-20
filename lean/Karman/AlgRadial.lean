import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Radial integrals for the two algebraic wake bounds, including the reflected collar. -/

open MeasureTheory

namespace Karman.Wake

/-- Integrate the angular majorants with decay powers two and five halves. -/
theorem alg_radial {l : ℝ} (hl : 0 < l) (f g : ℝ → ℝ)
    (hf : ∀ r : ℝ, 1599 < r → f r ≤ 2 * Real.pi / r^2)
    (hg : ∀ r : ℝ, 1599 < r → g r ≤ 2 * Real.pi / Real.sqrt (2*l*r) / r^2) :
    (∫ r in Set.Ioi (1599 : ℝ), f r) ≤ 2 * Real.pi / 1599 ∧
    (∫ r in Set.Ioi (1599 : ℝ), g r) ≤ 4 * Real.pi / (3 * Real.sqrt (2*l) * 1599 *
      Real.sqrt 1599) := by
  have hc : (0 : ℝ) < 1599 := by norm_num
  constructor
  · by_cases hi : IntegrableOn f (Set.Ioi 1599)
    · have hp : (-2 : ℝ) < -1 := by norm_num
      calc
        (∫ r in Set.Ioi (1599 : ℝ), f r) ≤
            ∫ r in Set.Ioi (1599 : ℝ), 2 * Real.pi * r ^ (-2 : ℝ) := by
          refine setIntegral_mono_on hi ((integrableOn_Ioi_rpow_of_lt hp hc).const_mul _)
            measurableSet_Ioi ?_
          intro r hr
          rw [Real.rpow_neg (hc.trans hr).le, Real.rpow_two, ← div_eq_mul_inv]
          exact hf r hr
        _ = _ := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hc,
            show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
          ring
    · rw [integral_undef hi]
      positivity
  · by_cases hi : IntegrableOn g (Set.Ioi 1599)
    · have hp : -(2 + 1 / 2 : ℝ) < -1 := by norm_num
      calc
        (∫ r in Set.Ioi (1599 : ℝ), g r) ≤
            ∫ r in Set.Ioi (1599 : ℝ), 2 * Real.pi / Real.sqrt (2*l) *
              r ^ (-(2 + 1 / 2) : ℝ) := by
          refine setIntegral_mono_on hi ((integrableOn_Ioi_rpow_of_lt hp hc).const_mul _)
            measurableSet_Ioi ?_
          intro r hr
          have hr' : 0 < r := hc.trans hr
          refine (hg r hr).trans_eq ?_
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2*l), Real.rpow_neg hr'.le,
            Real.rpow_add hr', Real.rpow_two, ← Real.sqrt_eq_rpow]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = _ := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hc,
            show -(2 + 1 / 2 : ℝ) + 1 = -(1 + 1 / 2) by norm_num,
            Real.rpow_neg hc.le, Real.rpow_add hc, Real.rpow_one, ← Real.sqrt_eq_rpow]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    · rw [integral_undef hi]
      positivity

#print axioms alg_radial

end Karman.Wake
