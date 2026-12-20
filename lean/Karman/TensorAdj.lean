import Karman.SymMass
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Karman.Wake
open MeasureTheory

/-- When the differentiated field is fixed, test the tensor at the
representing vector and use the fourth moment bound for that test. -/
theorem tensor_adj {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (Y : E) (T : E → F) (G : F) (a b : α → ℂ) (c d : E → α → ℂ)
    (A : α → ℝ) (B : E → α → ℝ)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : ∀ᵐ t ∂μ, A t = ‖a t‖^2 + ‖b t‖^2)
    (hb : ∀ w, ∀ᵐ t ∂μ, B w t = ‖c w t‖^2 + ‖d w t‖^2)
    (hA : MeasureTheory.MemLp A 2 μ) (hB : ∀ w, MeasureTheory.MemLp (B w) 2 μ)
    (h1 : (∫ t, A t ^ 2 ∂μ) ≤ x^4) (h2 : ∀ w, (∫ t, B w t ^ 2 ∂μ) ≤ (y*‖w‖)^4)
    (ht : ∀ w, ‖T w‖ ^ 2 = ∫ t, 2 * (‖a t*c w t-b t*d w t‖^2 + ‖a t*d w t+b t*c w t‖^2) ∂μ)
    (hg : 2 * ‖G‖ ^ 2 ≤ z ^ 2)
    (hY : ∀ w, ‖inner ℂ Y w‖ = ‖inner ℂ (T w) G‖) :
    ‖Y‖ ≤ Real.sqrt 2 * x * (y*z) := by
  have hp := mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hx) (mul_nonneg hy hz)
  by_cases h0 : Y = 0
  · rw [h0, norm_zero]
    exact hp
  have hT : ‖T Y‖ ^ 2 ≤ 4 * (x * (y * ‖Y‖)) ^ 2 := by
    let C := fun t => 2 * (‖a t*c Y t-b t*d Y t‖^2 + ‖a t*d Y t+b t*c Y t‖^2)
    rw [ht Y]
    change (∫ t, C t ∂μ) ≤ 4 * (x * (y * ‖Y‖)) ^ 2
    by_cases hi : Integrable C μ
    · exact sym_mass μ a b (c Y) (d Y) A (B Y) C x (y * ‖Y‖) ha (hb Y)
        (Filter.Eventually.of_forall fun _ => rfl) hi hA (hB Y) h1 (h2 Y)
    · rw [integral_undef hi]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h0)
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (T Y) G
  rw [← hY Y, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at hcs
  refine hcs.trans (le_of_sq_le_sq ?_ (mul_nonneg hp (norm_nonneg Y)))
  calc
    (‖T Y‖ * ‖G‖) ^ 2 = ‖T Y‖ ^ 2 * ‖G‖ ^ 2 := mul_pow _ _ _
    _ ≤ 4 * (x * (y * ‖Y‖)) ^ 2 * ‖G‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hT (sq_nonneg _)
    _ = 2 * (x * (y * ‖Y‖)) ^ 2 * (2 * ‖G‖ ^ 2) := by ring
    _ ≤ 2 * (x * (y * ‖Y‖)) ^ 2 * z ^ 2 :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two (sq_nonneg _))
    _ = (Real.sqrt 2 * x * (y*z) * ‖Y‖) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt zero_le_two]
      ring

#print axioms tensor_adj

end Karman.Wake
