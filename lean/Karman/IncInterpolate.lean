import Karman.IncFifth

namespace Karman.Wake

open MeasureTheory

/-- Cauchy–Schwarz for the geometric mean of two nonnegative densities. -/
private lemma inc_square {α : Type} [MeasurableSpace α] (μ : Measure α)
    (A B E : α → ℝ)
    (ha : ∀ᵐ t ∂μ, 0 ≤ A t) (hb : ∀ᵐ t ∂μ, 0 ≤ B t) (he : ∀ᵐ t ∂μ, 0 ≤ E t)
    (ht : ∀ᵐ t ∂μ, E t ^ 2 = A t * B t)
    (hA : Integrable A μ) (hB : Integrable B μ) :
    (∫ t, E t ∂μ) ^ 2 ≤ (∫ t, A t ∂μ) * (∫ t, B t ∂μ) := by
  let a := ∫ t, A t ∂μ
  let e := ∫ t, E t ∂μ
  have ha₀ : 0 ≤ a := integral_nonneg_of_ae ha
  have he₀ : 0 ≤ e := integral_nonneg_of_ae he
  change e ^ 2 ≤ a * (∫ t, B t ∂μ)
  rcases ha₀.eq_or_lt with hz | hp
  · have hAz := (integral_eq_zero_iff_of_nonneg_ae ha hA).mp hz.symm
    have hEz : E =ᵐ[μ] 0 := by
      filter_upwards [hAz, ht] with t htA htE
      simpa [htA] using htE
    have hez : e = 0 := by
      unfold e
      simp only [integral_congr_ae hEz, Pi.zero_apply, integral_zero]
    simp [hez, ← hz]
  -- Integrate AM–GM with weights e² and a², then cancel the common factor a.
  have hi : (∫ t, 2 * e * a * E t ∂μ) ≤ ∫ t, e ^ 2 * A t + a ^ 2 * B t ∂μ := by
    refine integral_mono_of_nonneg ?_ ((hA.const_mul _).add (hB.const_mul _)) ?_
    · filter_upwards [he] with t htE
      exact mul_nonneg (by positivity) htE
    · filter_upwards [ha, hb, ht] with t htA htB htE
      change 2 * e * a * E t ≤ e ^ 2 * A t + a ^ 2 * B t
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [mul_pow, htE]
      linarith only [sq_nonneg (e ^ 2 * A t - a ^ 2 * B t)]
  rw [integral_add (hA.const_mul _) (hB.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  change 2 * e * a * e ≤ e ^ 2 * a + a ^ 2 * (∫ t, B t ∂μ) at hi
  apply le_of_mul_le_mul_right _ hp
  linarith only [hi]

/-- Interpolate the second and fourth moments to bound the third norm and
the square of the 12/5 norm of the increment. -/
theorem inc_interpolate {α : Type} [MeasurableSpace α] (μ : Measure α)
    (A B C E : α → ℝ) (d f z w : ℝ)
    (ha : ∀ᵐ t ∂μ, 0 ≤ A t) (hb : ∀ᵐ t ∂μ, 0 ≤ B t)
    (hc : ∀ᵐ t ∂μ, 0 ≤ C t) (he : ∀ᵐ t ∂μ, 0 ≤ E t)
    (ht : ∀ᵐ t ∂μ, C t ^ 5 = A t ^ 4 * B t)
    (ht' : ∀ᵐ t ∂μ, E t ^ 2 = A t * B t)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hd' : (∫ t, A t ∂μ) ≤ d^2) (hf' : (∫ t, B t ∂μ) ≤ f^4)
    (hz : z^6 = (∫ t, E t ∂μ)^2) (hw : w^6 = (∫ t, C t ∂μ)^5)
    (h₁ : d*f^2 ≤ 0.000071^3) (h₂ : d^4*f^2 ≤ (1.32e-8)^3) :
    z ≤ 0.000071 ∧ w ≤ 1.32e-8 := by
  have hb₀ := integral_nonneg_of_ae hb
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by norm_num)
    calc
      z ^ 6 = (∫ t, E t ∂μ) ^ 2 := hz
      _ ≤ (∫ t, A t ∂μ) * (∫ t, B t ∂μ) := inc_square μ A B E ha hb he ht' hA hB
      _ ≤ d ^ 2 * f ^ 4 := mul_le_mul hd' hf' hb₀ (sq_nonneg d)
      _ = (d * f ^ 2) ^ 2 := by ring
      _ ≤ ((0.000071 : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (mul_nonneg hd (pow_nonneg hf 2)) h₁ 2
      _ = _ := by rw [← pow_mul]
  · apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by norm_num)
    calc
      w ^ 6 = (∫ t, C t ∂μ) ^ 5 := hw
      _ ≤ (∫ t, A t ∂μ) ^ 4 * (∫ t, B t ∂μ) := inc_fifth μ A B C ha hb hc ht hA hB
      _ ≤ (d ^ 2) ^ 4 * f ^ 4 :=
        mul_le_mul (pow_le_pow_left₀ (integral_nonneg_of_ae ha) hd' 4) hf' hb₀ (by positivity)
      _ = (d ^ 4 * f ^ 2) ^ 2 := by ring
      _ ≤ ((1.32e-8 : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h₂ 2
      _ = _ := by rw [← pow_mul]

#print axioms inc_square
#print axioms inc_interpolate

end Karman.Wake
