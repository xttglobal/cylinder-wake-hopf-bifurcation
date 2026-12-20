import Karman.Localization
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake

/-- The normalized pairing intertwines the quarter turn with multiplication by
`I` and reads the scaled mass vector as `I`. -/
theorem mode_read {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : F →L[ℝ] ℂ) (Y : F →L[ℝ] E) (z : E) (D : ℂ)
    (hP : ∀ x, P x = inner ℂ z (Y x) / D) (hD : D ≠ 0)
    (J : F →L[ℝ] F) (b : F) (p : E) (M : E →L[ℂ] E)
    (hd : D = inner ℂ z (M p) / (T0 : ℂ))
    (hj : ∀ x, Y (J x) = Complex.I • Y x)
    (hb : Y b = (Complex.I / (T0 : ℂ)) • M p) :
    (∀ x, P (J x) = Complex.I * P x) ∧ P b = Complex.I := by
  constructor
  · intro x
    rw [hP, hj, inner_smul_right, mul_div_assoc, hP]
  · rw [hP, hb, inner_smul_right, div_mul_eq_mul_div, mul_div_assoc Complex.I,
      ← hd, mul_div_cancel_right₀ _ hD]

#print axioms mode_read

end Karman.Wake
