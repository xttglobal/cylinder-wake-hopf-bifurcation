import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Karman.Wake

open Filter MeasureTheory Set
open scoped Topology

/-- Integrating from both ends bounds each squared slice norm by half of
the total variation along the axis. -/
theorem inc_axial_trace (f g : ℝ → ℝ) (B Z : ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hi : Integrable g)
    (hm : Tendsto f atBot (𝓝 0)) (hp : Tendsto f atTop (𝓝 0))
    (hg : (∫ t, |g t|) ≤ 2*B*Z) (t : ℝ) :
    f t ≤ B*Z := by
  have hleft : |∫ x in Iic t, g x| ≤ ∫ x in Iic t, |g x| :=
    abs_integral_le_integral_abs
  have hright : |∫ x in Ioi t, g x| ≤ ∫ x in Ioi t, |g x| :=
    abs_integral_le_integral_abs
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (a := t) (fun x _ => hf x)
    hi.integrableOn hm, sub_zero] at hleft
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun x _ => hf x)
    hi.integrableOn hp, zero_sub, abs_neg] at hright
  rw [← integral_add_compl (s := Iic t) measurableSet_Iic hi.abs, compl_Iic] at hg
  refine (le_abs_self _).trans (le_of_mul_le_mul_left ?_ zero_lt_two)
  rw [← mul_assoc, two_mul]
  exact (add_le_add hleft hright).trans hg

#print axioms inc_axial_trace

end Karman.Wake
