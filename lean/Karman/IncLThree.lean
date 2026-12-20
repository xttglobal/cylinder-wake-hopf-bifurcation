import Karman.MeanWake

namespace Karman.Wake
open MeasureTheory Real Set

/-- The omitted second velocity component on the collar and exterior has
L³ norm at most 0.040 after integrating its cubed polar bound. -/
theorem inc_lthree (L : ℝ) (t : ℝ → ℝ)
    (h : L^3 ≤ ∫ r in Set.Ioi (1599:ℝ), t r)
    (ht : ∀ r ∈ Set.Ioi (1599:ℝ), 0 ≤ t r ∧ t r ≤ 0.2469^3 * (2*Real.pi/r^2)) :
    L ≤ 0.040 := by
  have hp : (-2 : ℝ) < -1 := by norm_num
  have hc : (0 : ℝ) < 1599 := by norm_num
  have hπ := Real.pi_lt_d2.le
  apply (Odd.pow_le_pow (n := 3) ⟨1, rfl⟩).mp
  calc
    L^3 ≤ ∫ r in Ioi (1599:ℝ), t r := h
    _ ≤ ∫ r in Ioi (1599:ℝ), 0.2469^3 * (2*π * r ^ (-2:ℝ)) := by
      refine setIntegral_mono_of_nonneg (fun r hr => (ht r hr).1) ?_
        (((integrableOn_Ioi_rpow_of_lt hp hc).const_mul _).const_mul _)
      intro r hr
      rw [Real.rpow_neg (hc.trans hr).le, Real.rpow_two, ← div_eq_mul_inv]
      exact (ht r hr).2
    _ = 0.2469^3 * (2*π / 1599) := by
      rw [integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt hp hc,
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    _ ≤ 0.2469^3 * (2*3.15 / 1599) := by gcongr
    _ ≤ 0.040^3 := by norm_num

#print axioms inc_lthree

end Karman.Wake
