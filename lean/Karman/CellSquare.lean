import Karman.CurlProduct
import Mathlib.Analysis.Real.Sqrt

namespace Karman.Wake
open MeasureTheory

/-- Transfer the total integral bound to the sum of squared cell norms. -/
theorem cell_square {α : Type} [MeasurableSpace α] (μ : Fin 9 → Measure α)
    (q : α → ℝ) (d : ℝ) (h : (∑ i, ∫ t, (q t)^2 ∂μ i) ≤ d^2) :
    (∑ i, (Real.sqrt (∫ t, (q t)^2 ∂μ i))^2) ≤ d^2 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) h
  intro i _
  exact Real.sq_sqrt (integral_nonneg fun t => sq_nonneg (q t))

#print axioms cell_square

end Karman.Wake
