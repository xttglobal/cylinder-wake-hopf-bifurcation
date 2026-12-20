import Karman.CurlProduct

namespace Karman.Wake
open MeasureTheory

/-- Transfer the total fourth-moment bound over the nine cells to the quadratic term. -/
theorem cell_quad {α : Type} [MeasurableSpace α] (μ : Fin 9 → Measure α)
    (q : α → ℝ) (d : ℝ) (h : (∑ i, ∫ t, (q t)^4 ∂μ i) ≤ d^4) :
    (∑ i, ∫ t, (q t^2/2)^2 ∂μ i) ≤ (d*d/2)^2 := by
  have hq (x : ℝ) : (x^2/2)^2 = x^4/2^2 := by rw [div_pow, ← pow_mul]
  calc
    _ = (∑ i, ∫ t, (q t)^4 ∂μ i) / 2^2 := by
      simp only [hq, integral_div, Finset.sum_div]
    _ ≤ d^4 / 2^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

#print axioms cell_quad

end Karman.Wake
