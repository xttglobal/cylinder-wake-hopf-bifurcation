import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Angular Gaussian bounds for the wake

The angular integral contributes a second factor of `1 / √r` to the cubed
amplitude with polar area weight. In the downstream region half of the
exponent can be reserved for radial decay.
-/

open MeasureTheory Real

namespace Karman.Wake

/-- Integrate an angular Gaussian majorant with a fixed nonnegative multiplier. -/
theorem gauss_angle_majorant {a r m : ℝ} (ha : 0 < a) (hr : 0 < r) (hm : 0 ≤ m)
    (f : ℝ → ℝ)
    (hf : ∀ θ, f θ ≤ exp (-(a * r / π ^ 2) * θ ^ 2) * m / √r) :
    (∫ θ : ℝ, f θ) ≤ √(π ^ 3 / a) / r * m := by
  by_cases hi : Integrable f
  · have hb : 0 < a * r / π ^ 2 := by positivity
    have hrad : π / (a * r / π ^ 2) = π ^ 3 / a / r := by
      rw [div_div_eq_mul_div, div_div, show π * π ^ 2 = π ^ 3 by ring]
    calc
      (∫ θ : ℝ, f θ) ≤ ∫ θ : ℝ, exp (-(a * r / π ^ 2) * θ ^ 2) * m / √r :=
        integral_mono hi (((integrable_exp_neg_mul_sq hb).mul_const m).div_const _) hf
      _ = √(π ^ 3 / a) / r * m := by
        rw [integral_div, integral_mul_const, integral_gaussian, hrad,
          Real.sqrt_div (by positivity : 0 ≤ π ^ 3 / a), ← div_mul_eq_mul_div,
          div_div, Real.mul_self_sqrt hr.le]
  · rw [integral_undef hi]
    positivity

/-- Use half the exponent for the angular Gaussian and half for downstream decay. -/
theorem gauss_angle {l r s : ℝ} (hl : 0 < l) (hr : 0 < r) (y f : ℝ → ℝ)
    (hf : ∀ θ, f θ = 0 ∨ (f θ ≤ exp (-3 * (y θ) ^ 2) / √r ∧
      l * r * θ ^ 2 / π ^ 2 ≤ (y θ) ^ 2 ∧ l * s / 2 ≤ (y θ) ^ 2)) :
    (∫ θ : ℝ, f θ) ≤ √(π ^ 3 / (1.5 * l)) / r * exp (-(3 * l / 4) * s) := by
  apply gauss_angle_majorant (by positivity) hr (exp_pos _).le
  intro θ
  rcases hf θ with hzero | ⟨hbound, hθ, hs⟩
  · rw [hzero]
    positivity
  refine hbound.trans (div_le_div_of_nonneg_right ?_ (sqrt_nonneg r))
  rw [← Real.exp_add, Real.exp_le_exp,
    show -(1.5 * l * r / π ^ 2) * θ ^ 2 = -(3 / 2) * (l * r * θ ^ 2 / π ^ 2) by
      norm_num <;> ring]
  linarith only [hθ, hs]

/-- On the reflected collar the whole exponent is available for angular decay. -/
theorem gauss_angle_full {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (y f : ℝ → ℝ)
    (hf : ∀ θ, f θ = 0 ∨ (f θ ≤ exp (-3 * (y θ) ^ 2) / √r ∧
      l * r * θ ^ 2 / π ^ 2 ≤ (y θ) ^ 2)) :
    (∫ θ : ℝ, f θ) ≤ √(π ^ 3 / (3 * l)) / r := by
  rw [← mul_one (√(π ^ 3 / (3 * l)) / r)]
  apply gauss_angle_majorant (by positivity) hr zero_le_one
  intro θ
  rw [mul_one]
  rcases hf θ with hzero | ⟨hbound, hθ⟩
  · rw [hzero]
    positivity
  refine hbound.trans (div_le_div_of_nonneg_right ?_ (sqrt_nonneg r))
  rw [Real.exp_le_exp,
    show -(3 * l * r / π ^ 2) * θ ^ 2 = -3 * (l * r * θ ^ 2 / π ^ 2) by ring]
  linarith only [hθ]

#print axioms gauss_angle_majorant
#print axioms gauss_angle
#print axioms gauss_angle_full

end Karman.Wake
