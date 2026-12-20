import Karman.DoubleStep
import Mathlib.Tactic.Module

namespace Karman.Wake

/-- Expand the residual at `t` into its constant, linear and quadratic terms. -/
theorem double_expand {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x b f A U W : E) (l t s j d a₀ a₁ a₂ r : ℝ)
    (hl : |l-t| ≤ d)
    (h₀ : ‖b - A - t • U - (t*s) • W‖ ≤ a₀)
    (h₁ : ‖f - U - (s+t*j) • W‖ ≤ a₁) (h₂ : ‖(-j) • W‖ ≤ a₂)
    (hr : ‖x - (b + (l-t) • f - A - l • U - (l*(s+(l-t)*j)) • W)‖ ≤ r) :
    ‖x‖ ≤ a₀ + d*a₁ + d^2*a₂ + r := by
  refine double_step x _ _ _ (l-t) d a₀ a₁ a₂ r hl h₀ h₁ h₂ ?_
  have he : b - A - t • U - (t*s) • W + (l-t) • (f - U - (s+t*j) • W) +
      (l-t)^2 • ((-j) • W) = b + (l-t) • f - A - l • U - (l*(s+(l-t)*j)) • W := by
    module
  rw [he]
  exact hr

#print axioms double_expand

end Karman.Wake
