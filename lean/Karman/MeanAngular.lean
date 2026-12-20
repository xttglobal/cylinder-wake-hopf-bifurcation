import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- The angular multiplier bound after splitting the modes at 10000. -/
theorem mean_angular (f g r : ℝ) (h : g^2 + 0.186^2*f^2 ≤ r^2)
    (hh : (harmonic 10000 : ℝ) ≤ 11) :
    (7.38 + 2*(harmonic 10000 : ℝ))/6.28*f^2 + (f^2/6.28 + 1600*f*g)/10001 ≤ (12*r)^2 := by
  generalize (harmonic 10000 : ℝ) = H at hh ⊢
  norm_num at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_right hh (sq_nonneg f),
    sq_nonneg (f - g), sq_nonneg g, sq_nonneg f]

#print axioms mean_angular

end Karman.Wake
