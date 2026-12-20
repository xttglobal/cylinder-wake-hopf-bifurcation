import Karman.SymMass
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake
open MeasureTheory

/-- Bound the tensor pairing at a fixed test field by the two fourth moments. -/
theorem overlap_tensor {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {α : Type} [MeasurableSpace α] (μ : Measure α)
    (T S : G) (a b c d : α → ℂ) (A B : α → ℝ)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : ∀ᵐ t ∂μ, A t = ‖a t‖^2 + ‖b t‖^2)
    (hb : ∀ᵐ t ∂μ, B t = ‖c t‖^2 + ‖d t‖^2)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h1 : (∫ t, A t ^ 2 ∂μ) ≤ x^4) (h2 : (∫ t, B t ^ 2 ∂μ) ≤ y^4)
    (ht : ‖T‖ ^ 2 = ∫ t, 2 * (‖a t*c t-b t*d t‖^2 + ‖a t*d t+b t*c t‖^2) ∂μ)
    (hg : 2 * ‖S‖ ^ 2 ≤ z ^ 2) :
    ‖inner ℂ T S‖ ≤ Real.sqrt 2 * y * x * z := by
  have hT : ‖T‖ ^ 2 ≤ 4 * (x * y) ^ 2 := by
    let C := fun t => 2 * (‖a t*c t-b t*d t‖^2 + ‖a t*d t+b t*c t‖^2)
    rw [ht]
    change (∫ t, C t ∂μ) ≤ 4 * (x * y) ^ 2
    by_cases hi : Integrable C μ
    · exact sym_mass μ a b c d A B C x y ha hb
        (Filter.Eventually.of_forall fun _ => rfl) hi hA hB h1 h2
    · rw [integral_undef hi]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
  refine (norm_inner_le_norm (𝕜 := ℂ) T S).trans (le_of_sq_le_sq ?_ (by positivity))
  calc
    (‖T‖ * ‖S‖) ^ 2 = ‖T‖ ^ 2 * ‖S‖ ^ 2 := mul_pow _ _ _
    _ ≤ 4 * (x * y) ^ 2 * ‖S‖ ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
    _ = 2 * (x * y) ^ 2 * (2 * ‖S‖ ^ 2) := by ring
    _ ≤ 2 * (x * y) ^ 2 * z ^ 2 :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two (sq_nonneg _))
    _ = (Real.sqrt 2 * y * x * z) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt zero_le_two]
      ring

#print axioms overlap_tensor

end Karman.Wake
