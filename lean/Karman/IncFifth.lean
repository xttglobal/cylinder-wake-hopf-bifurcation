import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

open MeasureTheory

/-- Weighted arithmetic-geometric mean with weights 4/5 and 1/5. -/
private lemma fifth_mean {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z ^ 5 = x ^ 4 * y) : 5 * z ≤ 4 * x + y := by
  apply (Odd.pow_le_pow (n := 5) ⟨2, rfl⟩).mp
  rw [mul_pow, h]
  have hp : 0 ≤ 1024 * x ^ 3 + 203 * x ^ 2 * y + 22 * x * y ^ 2 + y ^ 3 := by
    positivity
  linarith only [mul_nonneg hp (sq_nonneg (x - y))]

/-- Integral interpolation for a mixed density with exponents 4/5 and 1/5.
Taking the endpoint densities to be the second and fourth powers gives the
intermediate exponent 12/5. -/
theorem inc_fifth {α : Type} [MeasurableSpace α] (μ : Measure α)
    (A B C : α → ℝ)
    (ha : ∀ᵐ t ∂μ, 0 ≤ A t) (hb : ∀ᵐ t ∂μ, 0 ≤ B t) (hc : ∀ᵐ t ∂μ, 0 ≤ C t)
    (ht : ∀ᵐ t ∂μ, C t ^ 5 = A t ^ 4 * B t)
    (hA : Integrable A μ) (hB : Integrable B μ) :
    (∫ t, C t ∂μ) ^ 5 ≤ (∫ t, A t ∂μ) ^ 4 * (∫ t, B t ∂μ) := by
  let a := ∫ t, A t ∂μ
  let c := ∫ t, C t ∂μ
  have ha₀ : 0 ≤ a := integral_nonneg_of_ae ha
  have hc₀ : 0 ≤ c := integral_nonneg_of_ae hc
  change c ^ 5 ≤ a ^ 4 * (∫ t, B t ∂μ)
  rcases ha₀.eq_or_lt with hz | hp
  · have hAz := (integral_eq_zero_iff_of_nonneg_ae ha hA).mp hz.symm
    have hCz : C =ᵐ[μ] 0 := by
      filter_upwards [hAz, ht] with t htA htC
      simpa [htA] using htC
    have hcz : c = 0 := by
      unfold c
      simp only [integral_congr_ae hCz, Pi.zero_apply, integral_zero]
    simp [hcz, ← hz]
  -- Scale A and B by c⁵ and a⁵ so the mixed term integrates to 5ac⁵.
  have hi : (∫ t, 5 * c ^ 4 * a * C t ∂μ) ≤
      ∫ t, 4 * c ^ 5 * A t + a ^ 5 * B t ∂μ := by
    refine integral_mono_of_nonneg ?_ ((hA.const_mul _).add (hB.const_mul _)) ?_
    · filter_upwards [hc] with t htC
      exact mul_nonneg (by positivity) htC
    · filter_upwards [ha, hb, ht] with t htA htB htC
      change 5 * c ^ 4 * a * C t ≤ 4 * c ^ 5 * A t + a ^ 5 * B t
      rw [show 5 * c ^ 4 * a * C t = 5 * (c ^ 4 * a * C t) by ring, mul_assoc 4]
      apply fifth_mean (by positivity) (by positivity)
      rw [mul_pow, htC]
      ring
  rw [integral_add (hA.const_mul _) (hB.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  change 5 * c ^ 4 * a * c ≤ 4 * c ^ 5 * a + a ^ 5 * (∫ t, B t ∂μ) at hi
  apply le_of_mul_le_mul_right _ hp
  linarith only [hi]

#print axioms inc_fifth

end Karman.Wake
