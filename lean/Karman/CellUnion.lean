import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Karman.Wake
open MeasureTheory

/-- The nine disjoint cells capture at most the full integral of a nonnegative density. -/
theorem cell_union {α : Type} [MeasurableSpace α] (μ : Measure α) (s : Fin 9 → Set α)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s))
    (f : α → ℝ) (hf : Integrable f μ) (hn : ∀ t, 0 ≤ f t) :
    (∑ i, ∫ t, f t ∂μ.restrict (s i)) ≤ ∫ t, f t ∂μ := by
  rw [← integral_iUnion_fintype hs hd (fun _ => hf.integrableOn)]
  exact setIntegral_le_integral hf (ae_of_all μ hn)

#print axioms cell_union

end Karman.Wake
