import Mathlib.Analysis.Normed.Operator.Basic

/-! Local boundedness of the coefficient of the steady parameter. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- A locally bounded branch gives a locally bounded quadratic coefficient. -/
theorem steady_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] F) (N : E →L[ℝ] E →L[ℝ] F) (d : F)
    (a : ℝ → E) (l : ℝ) (ha : ∃ C : ℝ, ∀ᶠ s in 𝓝 l, ‖a s‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 l, ‖d + M (a s) + N (a s) (a s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ha
  refine ⟨‖d‖ + ‖M‖ * C + ‖N‖ * C * C, ?_⟩
  filter_upwards [hC] with s hs
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_add_le _ _).trans (add_le_add le_rfl (M.le_opNorm_of_le hs))
  · exact (N (a s)).le_of_opNorm_le_of_le (N.le_opNorm_of_le hs) hs

#print axioms steady_bound

end Karman.Wake
