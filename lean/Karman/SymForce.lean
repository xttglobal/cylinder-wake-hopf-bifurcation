import Karman.TensorMass

namespace Karman.Wake
open MeasureTheory

/-- The symmetric bilinear forcing gains the factor `l / 2` in the stress pairing. -/
theorem sym_force {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (Y : E) (T : F) (G : E →ₗ[ℂ] F)
    (a b c d : α → ℂ) (A B : α → ℝ) (x y l W : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (hw : l ≤ W)
    (ha : ∀ᵐ t ∂μ, A t = ‖a t‖^2 + ‖b t‖^2)
    (hb : ∀ᵐ t ∂μ, B t = ‖c t‖^2 + ‖d t‖^2)
    (hA : MeasureTheory.MemLp A 2 μ) (hB : MeasureTheory.MemLp B 2 μ)
    (h1 : (∫ t, A t ^ 2 ∂μ) ≤ x^4) (h2 : (∫ t, B t ^ 2 ∂μ) ≤ y^4)
    (ht : ‖T‖ ^ 2 = ∫ t, 2 * (‖a t*c t-b t*d t‖^2 + ‖a t*d t+b t*c t‖^2) ∂μ)
    (hg : ∀ z, 2 * ‖G z‖ ^ 2 ≤ ‖z‖ ^ 2)
    (hy' : ∀ z, inner ℂ Y z = (l / 2 : ℂ) * inner ℂ T (G z)) :
    ‖Y‖ ≤ W / Real.sqrt 2 * x * y := by
  let r : ℂ := ↑(l / 2 : ℝ)
  have hpair (z : E) : inner ℂ Y z = r * inner ℂ T (G z) := by
    simpa [r] using hy' z
  by_cases hr : r = 0
  · have hY : Y = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), hpair, hr, zero_mul]
    rw [hY, norm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg (hl.trans hw) (Real.sqrt_nonneg _)) hx) hy
  have hc : starRingEnd ℂ r = r := Complex.conj_ofReal _
  have hscaled (z : E) : inner ℂ (r⁻¹ • Y) z = inner ℂ T (G z) := by
    rw [inner_smul_left, map_inv₀, hc, hpair, inv_mul_cancel_left₀ hr]
  have h := tensor_mass μ (r⁻¹ • Y) T G a b c d A B x y hx hy ha hb hA hB h1 h2 ht hg hscaled
  calc
    ‖Y‖ = ‖r‖ * ‖r⁻¹ • Y‖ := by rw [← norm_smul, smul_inv_smul₀ hr]
    _ ≤ ‖r‖ * (Real.sqrt 2 * x * y) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = l / Real.sqrt 2 * x * y := by
      have hn : ‖r‖ = l / 2 := by
        rw [show r = ↑(l / 2 : ℝ) from rfl, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hl zero_le_two)]
      rw [hn, div_eq_mul_inv l (Real.sqrt 2), ← Real.sqrt_div_self]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hw (Real.sqrt_nonneg _)) hx) hy

#print axioms sym_force

end Karman.Wake
