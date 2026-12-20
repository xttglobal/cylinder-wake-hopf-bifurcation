import Karman.IncSymbol
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace Karman.Wake
open MeasureTheory

/-- The second incident row has multiplier bounded by the reciprocal drift. -/
theorem inc_second_row {E : Type} [NormedAddCommGroup E]
    (l S : ℝ) (hl : 0 < l) (hs : 0 ≤ S) (f : E) (q : ℂ → ℝ)
    (hi : Integrable (fun k => q k ^ 2)) (hq : (∫ k, q k ^ 2) ≤ S^2)
    (hf : ‖f‖^2 ≤ ∫ k, (k.re / Real.sqrt ((k.re^2+k.im^2)^2+l^2*k.re^2))^2 * q k ^ 2) :
    ‖f‖ ≤ S/l := by
  refine le_of_sq_le_sq (hf.trans ?_) (div_nonneg hs hl.le)
  calc
    _ ≤ ∫ k, (1/l)^2 * q k ^ 2 := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (hi.const_mul _) (ae_of_all _ fun k => ?_)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hk : k = 0
      · subst k
        simp [sq_nonneg]
      have hk' : 0 < k.re^2 + k.im^2 := by
        simpa only [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hk
      have hm := (inc_symbol l k.re k.im hl hk').2.2.2.2.2.1
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hm 2
    _ = (1/l)^2 * (∫ k, q k ^ 2) := integral_const_mul _ _
    _ ≤ (1/l)^2 * S^2 := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = (S/l)^2 := by rw [← mul_pow, div_mul_eq_mul_div, one_mul]

#print axioms inc_second_row

end Karman.Wake
