import Karman.SymMass
import Karman.TensorPrice

namespace Karman.Wake
open MeasureTheory

/-- The fourth moments control the representing vector of the symmetric stress pairing. -/
theorem tensor_mass {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (Y : E) (T : F) (G : E →ₗ[ℂ] F)
    (a b c d : α → ℂ) (A B : α → ℝ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ∀ᵐ t ∂μ, A t = ‖a t‖^2 + ‖b t‖^2)
    (hb : ∀ᵐ t ∂μ, B t = ‖c t‖^2 + ‖d t‖^2)
    (hA : MeasureTheory.MemLp A 2 μ) (hB : MeasureTheory.MemLp B 2 μ)
    (h1 : (∫ t, A t ^ 2 ∂μ) ≤ x^4) (h2 : (∫ t, B t ^ 2 ∂μ) ≤ y^4)
    (ht : ‖T‖ ^ 2 = ∫ t, 2 * (‖a t*c t-b t*d t‖^2 + ‖a t*d t+b t*c t‖^2) ∂μ)
    (hg : ∀ z, 2 * ‖G z‖ ^ 2 ≤ ‖z‖ ^ 2)
    (hy' : ∀ z, inner ℂ Y z = inner ℂ T (G z)) :
    ‖Y‖ ≤ Real.sqrt 2 * x * y := by
  refine tensor_price Y T G hx hy ?_ hg hy'
  let C := fun t => 2 * (‖a t*c t-b t*d t‖^2 + ‖a t*d t+b t*c t‖^2)
  rw [ht]
  change (∫ t, C t ∂μ) ≤ 4 * (x * y)^2
  by_cases hi : Integrable C μ
  · exact sym_mass μ a b c d A B C x y ha hb (Filter.Eventually.of_forall fun _ => rfl)
      hi hA hB h1 h2
  · rw [integral_undef hi]
    exact mul_nonneg (by norm_num) (sq_nonneg _)

#print axioms tensor_mass

end Karman.Wake
