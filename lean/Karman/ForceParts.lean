import Karman.IncInput

namespace Karman.Wake

open Incident

/-- Combine the three contributions to the fixed output in `incscalar.py`. -/
theorem force_parts (f p h m : ℝ)
    (data : ∃ u v w : ℝ, f = (23.49/2)*(u+v+w) ∧ |u| ≤ p*incD ∧
      |v| ≤ h*incD4*incD4/2 ∧ |w| ≤ 0.01/1600*(m*incD+incD*incD/2)) :
    |f| ≤ 23.49/2*(p*incD+h*incD4*incD4/2+0.01/1600*(m*incD+incD*incD/2)) := by
  obtain ⟨u, v, w, hf, hu, hv, hw⟩ := data
  have hscale : (0 : ℝ) ≤ 23.49/2 := by norm_num
  rw [hf, abs_mul, abs_of_nonneg hscale]
  apply mul_le_mul_of_nonneg_left _ hscale
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hu hv)) hw)

#print axioms force_parts

end Karman.Wake
