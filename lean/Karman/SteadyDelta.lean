import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! Exact differences of the quadratic steady residual. -/

namespace Karman.Wake

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linearizing at the first solution leaves a quadratic remainder and a parameter shift. -/
theorem steady_delta (T L M : E →L[ℝ] F) (N : E →L[ℝ] E →L[ℝ] F) (c d : F)
    (x y : E) (l s : ℝ)
    (hx : c + L x + l • (d + M x + N x x) = 0)
    (hy : c + L y + s • (d + M y + N y y) = 0)
    (ht : ∀ z, T z = L z + l • (M z + N z x + N x z)) :
    T (y - x) = (l - s) • (d + M y + N y y) - l • N (y - x) (y - x) := by
  rw [ht]
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  linear_combination (norm := module) hy - hx

/-- At a common parameter, the midpoint linearization kills the difference of solutions. -/
theorem steady_mid (T L M : E →L[ℝ] F) (N : E →L[ℝ] E →L[ℝ] F) (c d : F)
    (x y : E) (l : ℝ)
    (hx : c + L x + l • (d + M x + N x x) = 0)
    (hy : c + L y + l • (d + M y + N y y) = 0)
    (ht : ∀ z, T z = L z + l • (M z + N z ((2 : ℝ)⁻¹ • (x + y)) +
      N ((2 : ℝ)⁻¹ • (x + y)) z)) :
    T (y - x) = 0 := by
  rw [ht]
  simp only [map_sub, map_smul, map_add, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply]
  linear_combination (norm := module) hy - hx

#print axioms steady_delta
#print axioms steady_mid

end Karman.Wake
