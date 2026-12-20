import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

open MeasureTheory

/-- Cubing the weighted arithmetic-geometric mean inequality leaves a
nonnegative multiple of the square of the difference. -/
private lemma cubic_mean {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z ^ 3 = x ^ 2 * y) : 3 * z ≤ 2 * x + y := by
  apply (Odd.pow_le_pow (n := 3) ⟨1, rfl⟩).mp
  rw [mul_pow, h]
  linarith only [mul_nonneg (show 0 ≤ 8 * x + y by positivity) (sq_nonneg (x - y))]

/-- Weighted Fourier estimate for the fourth power of the 4/3 norm.
The energy and weight densities bound the mixed density by Hölder. -/
theorem fourier_weight {α : Type} [MeasurableSpace α] (μ : Measure α)
    (A B C : α → ℝ) (K V F : ℝ)
    (ha : ∀ᵐ t ∂μ, 0 ≤ A t) (hb : ∀ᵐ t ∂μ, 0 ≤ B t) (hc : ∀ᵐ t ∂μ, 0 ≤ C t)
    (ht : ∀ᵐ t ∂μ, C t ^ 3 = A t ^ 2 * B t)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hv : (∫ t, A t ∂μ) ≤ V ^ 2) (hk : (∫ t, B t ∂μ) ≤ Real.pi / K ^ 2)
    (hF : F ^ 4 = (∫ t, C t ∂μ) ^ 3) : F ^ 4 ≤ V ^ 4 * (Real.pi / K ^ 2) := by
  let a := ∫ t, A t ∂μ
  let c := ∫ t, C t ∂μ
  have ha₀ : 0 ≤ a := integral_nonneg_of_ae ha
  have hc₀ : 0 ≤ c := integral_nonneg_of_ae hc
  rw [hF]
  calc
    c ^ 3 ≤ a ^ 2 * (∫ t, B t ∂μ) := by
      rcases ha₀.eq_or_lt with hz | hp
      · have hAz := (integral_eq_zero_iff_of_nonneg_ae ha hA).mp hz.symm
        have hCz : C =ᵐ[μ] 0 := by
          filter_upwards [hAz, ht] with t htA htC
          simpa [htA] using htC
        have hcz : c = 0 := by
          unfold c
          simp only [integral_congr_ae hCz, Pi.zero_apply, integral_zero]
        simp [hcz, ← hz]
      -- Scale the two densities so that the integral of the first is a * c³.
      have hi : (∫ t, 3 * c ^ 2 * a * C t ∂μ) ≤
          ∫ t, 2 * c ^ 3 * A t + a ^ 3 * B t ∂μ := by
        refine integral_mono_of_nonneg ?_ ((hA.const_mul _).add (hB.const_mul _)) ?_
        · filter_upwards [hc] with t htC
          exact mul_nonneg (by positivity) htC
        · filter_upwards [ha, hb, ht] with t htA htB htC
          change 3 * c ^ 2 * a * C t ≤ 2 * c ^ 3 * A t + a ^ 3 * B t
          rw [show 3 * c ^ 2 * a * C t = 3 * (c ^ 2 * a * C t) by ring,
            mul_assoc 2]
          apply cubic_mean (by positivity) (by positivity)
          rw [mul_pow, htC]
          ring
      rw [integral_add (hA.const_mul _) (hB.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hi
      change 3 * c ^ 2 * a * c ≤ 2 * c ^ 3 * a + a ^ 3 * (∫ t, B t ∂μ) at hi
      apply le_of_mul_le_mul_right _ hp
      linarith only [hi]
    _ ≤ (V ^ 2) ^ 2 * (Real.pi / K ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ ha₀ hv 2) hk (integral_nonneg_of_ae hb) (sq_nonneg _)
    _ = _ := by ring

#print axioms fourier_weight

end Karman.Wake
