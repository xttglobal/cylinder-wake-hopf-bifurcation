import Karman.Statement
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

namespace Karman.Wake
open MeasureTheory
open scoped ContDiff

/-- Smooth tests supported in the exterior determine a locally integrable field a.e. for `dx`. -/
theorem test_ae (f : Point → ℝ) (hf : LocallyIntegrableOn f Ω dx)
    (ht : ∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, φ x * f x ∂dx) = 0) : ∀ᵐ x ∂dx, f x = 0 := by
  have hr : Continuous radius := ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hr
  have hmem : ∀ᵐ x ∂dx, x ∈ Ω := ae_restrict_mem (μ := volume) hΩ.measurableSet
  exact hmem.mp (hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf ht)

#print axioms test_ae

end Karman.Wake
