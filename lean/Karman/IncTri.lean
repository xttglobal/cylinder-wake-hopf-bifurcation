import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

namespace Karman.Wake

open Real MeasureTheory

/-- Weighted Cauchy–Schwarz for three terms, allowing zero weights. -/
private lemma weighted_sq_three {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (A B C x y z : ℝ) :
    (u * A * x + v * B * y + w * C * z) ^ 2 ≤
      (u * A * A + v * B * B + w * C * C) * (u * x ^ 2 + v * y ^ 2 + w * z ^ 2) := by
  apply sub_nonneg.mp
  calc
    0 ≤ u * v * (A * y - B * x) ^ 2 + u * w * (A * z - C * x) ^ 2 +
        v * w * (B * z - C * y) ^ 2 := by positivity
    _ = _ := by ring

/-- Bound the incident field by three profiles with known second moments. -/
theorem inc_tri (f g h p : ℝ → ℝ) (a b c A B C : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hg : (∫ y, g y ^ 2) ≤ A^2) (hh : (∫ y, h y ^ 2) ≤ B^2)
    (hp : (∫ y, p y ^ 2) ≤ C^2)
    (ig : Integrable (fun y => g y ^ 2)) (ih : Integrable (fun y => h y ^ 2))
    (ip : Integrable (fun y => p y ^ 2))
    (hf : ∀ y, |f y| ≤ a*g y+b*h y+c*p y) :
    √(∫ y, f y ^ 2) ≤ a*A+b*B+c*C := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  by_cases hi : Integrable (fun y => f y ^ 2)
  · have hu := div_nonneg ha hA.le
    have hv := div_nonneg hb hB.le
    have hw := div_nonneg hc hC.le
    have i₁ := ig.const_mul (a / A)
    have i₂ := ih.const_mul (b / B)
    have i₃ := ip.const_mul (c / C)
    calc
      _ ≤ ∫ y, (a*A+b*B+c*C) * (a/A * g y ^ 2 + b/B * h y ^ 2 + c/C * p y ^ 2) := by
        refine integral_mono hi (((i₁.fun_add i₂).fun_add i₃).const_mul _) ?_
        intro y
        have H := weighted_sq_three hu hv hw A B C (g y) (h y) (p y)
        rw [div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB.ne', div_mul_cancel₀ _ hC.ne'] at H
        exact (sq_le_sq.mpr ((hf y).trans (le_abs_self _))).trans H
      _ ≤ (a*A+b*B+c*C) * (a/A * A^2 + b/B * B^2 + c/C * C^2) := by
        rw [integral_const_mul, integral_add (i₁.fun_add i₂) i₃, integral_add i₁ i₂,
          integral_const_mul, integral_const_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg hu)
            (mul_le_mul_of_nonneg_left hh hv)) (mul_le_mul_of_nonneg_left hp hw)) (by positivity)
      _ = _ := by
        rw [sq A, sq B, sq C, ← mul_assoc (a / A), ← mul_assoc (b / B), ← mul_assoc (c / C),
          div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB.ne', div_mul_cancel₀ _ hC.ne', sq]
  · rw [integral_undef hi]
    exact sq_nonneg _

#print axioms inc_tri

end Karman.Wake
