import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The first mode coordinate as a continuous real-linear functional. -/

namespace Karman.Wake

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pair the extracted mode with the dual vector and divide by its normalization. -/
noncomputable def modeProj (Y : F →L[ℝ] E) (z : E) (D : ℂ) : F →L[ℝ] ℂ :=
  (((innerSL ℂ z).smulRight D⁻¹).restrictScalars ℝ).comp Y

omit [CompleteSpace E] in
theorem mode_proj (Y : F →L[ℝ] E) (z : E) (D : ℂ) (x : F) :
    modeProj Y z D x = inner ℂ z (Y x) / D := by
  rw [div_eq_mul_inv]
  rfl

#print axioms mode_proj

end Karman.Wake
