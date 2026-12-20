import Karman.FourierWeight
import Karman.PolarInt
import Karman.RadiusInt

open MeasureTheory

namespace Karman.Wake

/-- The weighted energy of a planar Fourier amplitude bounds the fourth
power of its L⁴ᐟ³ norm, with the constant from the radial integral. -/
theorem fourier_plane (D : ℂ → ℝ) (K V F : ℝ) (hK : 0 < K)
    (hD : ∀ᵐ z ∂volume, 0 ≤ D z)
    (hA : Integrable (fun z => (‖z‖ ^ 2 + K ^ 2) * D z ^ 2))
    (hv : (∫ z, (‖z‖ ^ 2 + K ^ 2) * D z ^ 2) ≤ V ^ 2)
    (hF : F ^ 4 = (∫ z, (D z) ^ (4 / 3 : ℝ)) ^ 3) :
    F ^ 4 ≤ V ^ 4 * (Real.pi / K ^ 2) := by
  have hk := polar_int K hK (radius_int K hK)
  refine fourier_weight volume (fun z => (‖z‖ ^ 2 + K ^ 2) * D z ^ 2)
    (fun z => 1 / (‖z‖ ^ 2 + K ^ 2) ^ 2) (fun z => D z ^ (4 / 3 : ℝ))
    K V F ?_ ?_ ?_ ?_ hA ?_ hv hk.le hF
  · exact Filter.Eventually.of_forall fun z => mul_nonneg (by positivity) (sq_nonneg _)
  · exact Filter.Eventually.of_forall fun z => div_nonneg zero_le_one (sq_nonneg _)
  · exact hD.mono fun z hz => Real.rpow_nonneg hz _
  · filter_upwards [hD] with z hz
    rw [← Real.rpow_mul_natCast hz, show (4 / 3 : ℝ) * ↑(3 : ℕ) = ↑(4 : ℕ) by norm_num,
      Real.rpow_natCast, mul_pow, mul_comm ((‖z‖ ^ 2 + K ^ 2) ^ 2), mul_assoc,
      mul_one_div, div_self (by positivity), mul_one, ← pow_mul]
  · apply Integrable.of_integral_ne_zero
    rw [hk]
    exact (div_pos Real.pi_pos (pow_pos hK 2)).ne'

#print axioms fourier_plane

end Karman.Wake
