import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace Karman.Wake

/-- The transverse derivative term `(∂z C₁)b` in the half-line product estimate. -/
theorem inc_product_price (l q : ℝ) (hl : 0 < l) (f b : ℝ → ℝ)
    (hq : q^2 ≤ ∫ t in Ioi (1600:ℝ), f t)
    (hf : ∀ t ∈ Ioi (1600:ℝ), 0 ≤ f t ∧
      f t ≤ 4.4^2 / (t*Real.sqrt t) * b t ^ 2 * (t/6)^2 * (1/(t/6)))
    (hi : IntegrableOn (fun t => b t ^ 2) (Ioi (1600:ℝ)))
    (hb : (∫ t in Ioi (1600:ℝ), b t ^ 2) ≤ 1/l^2) :
    q ≤ 4.4 * Real.sqrt (1/(40*6)) / l := by
  refine le_of_sq_le_sq (hq.trans ?_) (by positivity)
  calc
    _ ≤ ∫ t in Ioi (1600:ℝ), 4.4^2 / (40*6) * b t ^ 2 := by
      refine setIntegral_mono_of_nonneg (fun t ht => (hf t ht).1) ?_ (hi.const_mul _)
      intro t ht
      have ht' : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 1600) ht
      have hs : 40 ≤ Real.sqrt t :=
        Real.le_sqrt_of_sq_le (le_trans (by norm_num : (40 : ℝ)^2 ≤ 1600) (le_of_lt ht))
      refine (hf t ht).2.trans ?_
      calc
        _ = 4.4^2 / (Real.sqrt t * 6) * b t ^ 2 := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by norm_num)
            (mul_le_mul_of_nonneg_right hs (by norm_num))) (sq_nonneg _)
    _ = 4.4^2 / (40*6) * (∫ t in Ioi (1600:ℝ), b t ^ 2) := integral_const_mul _ _
    _ ≤ 4.4^2 / (40*6) * (1/l^2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (4.4 * Real.sqrt (1/(40*6)) / l)^2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring

#print axioms inc_product_price

end Karman.Wake
