import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake

/-- Orthogonality to the range of the stream operator makes the mode
functional vanish on the image of the physical operator. -/
theorem mode_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : F →L[ℝ] ℂ) (Y : F →L[ℝ] E) (z : E) (D : ℂ)
    (hP : ∀ x, P x = inner ℂ z (Y x) / D)
    (L : E →L[ℂ] E) (k : ℂ) (T : X → F) (V : X → E)
    (hz : ∀ v, inner ℂ z (L v) = 0)
    (hy : ∀ x, Y (T x) = k • L (V x)) :
    ∀ x, P (T x) = 0 := by
  intro x
  rw [hP, hy, inner_smul_right, hz, mul_zero, zero_div]

#print axioms mode_test

end Karman.Wake
