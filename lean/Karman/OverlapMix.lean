import Karman.SymMass
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake
open MeasureTheory

/-- Bound the tensor pairing directly by the measured mixed moment of the two fields. -/
theorem overlap_mix {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {α : Type} [MeasurableSpace α] (μ : Measure α)
    (T S : G) (a b c d : α → ℂ) (A B : α → ℝ)
    (p z : ℝ) (hz : 0 ≤ z)
    (ha : ∀ᵐ t ∂μ, A t = ‖a t‖^2 + ‖b t‖^2)
    (hb : ∀ᵐ t ∂μ, B t = ‖c t‖^2 + ‖d t‖^2)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hp : Real.sqrt (∫ t, A t * B t ∂μ) ≤ p)
    (ht : ‖T‖ ^ 2 = ∫ t, 2 * (‖a t*c t-b t*d t‖^2 + ‖a t*d t+b t*c t‖^2) ∂μ)
    (hg : 2 * ‖S‖ ^ 2 ≤ z ^ 2) :
    ‖inner ℂ T S‖ ≤ Real.sqrt 2 * p * z := by
  obtain ⟨hp₀, hp₂⟩ := Real.sqrt_le_iff.mp hp
  have hAB : Integrable (fun t => A t * B t) μ := hA.integrable_mul hB
  have hT : ‖T‖ ^ 2 ≤ 4 * p ^ 2 := by
    rw [ht]
    calc
      _ ≤ ∫ t, 4 * (A t * B t) ∂μ := by
        refine integral_mono_of_nonneg ?_ (hAB.const_mul 4) ?_
        · exact ae_of_all μ fun t =>
            mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _))
        · filter_upwards [ha, hb] with t hat hbt
          rw [hat, hbt, ← mul_assoc]
          exact sym_stress (a t) (b t) (c t) (d t)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hp₂ (by norm_num)
  refine (norm_inner_le_norm (𝕜 := ℂ) T S).trans (le_of_sq_le_sq ?_
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hp₀) hz))
  calc
    (‖T‖ * ‖S‖) ^ 2 = ‖T‖ ^ 2 * ‖S‖ ^ 2 := mul_pow _ _ _
    _ ≤ 4 * p ^ 2 * ‖S‖ ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
    _ = 2 * p ^ 2 * (2 * ‖S‖ ^ 2) := by ring
    _ ≤ 2 * p ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two (sq_nonneg _))
    _ = (Real.sqrt 2 * p * z) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]

#print axioms overlap_mix

end Karman.Wake
