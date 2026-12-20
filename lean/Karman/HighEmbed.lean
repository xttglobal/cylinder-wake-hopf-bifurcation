import Karman.Statement
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace Karman.Wake

open MeasureTheory

/-- An L² bound by the embedding norm forces the velocity to vanish on its kernel. -/
theorem high_embed {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : Jet ℂ → E) (C : ℝ)
    (h : ∀ v, Z v → lpNorm v.u 2 dx ≤ C * ‖V v‖) :
    ∀ v, Z v → V v = 0 → v.u =ᵐ[dx] 0 := by
  intro v hv hV
  have hbound := h v hv
  rw [hV, norm_zero, mul_zero] at hbound
  exact (lpNorm_eq_zero hv.2.1 two_ne_zero).mp (le_antisymm hbound lpNorm_nonneg)

#print axioms high_embed

end Karman.Wake
