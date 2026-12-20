import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Karman.Wake
open MeasureTheory

/-- Bound a cell integral by an L² bound on one factor and the L² norm of the other. -/
theorem cell_product {α : Type} [MeasurableSpace α] (μ : Measure α) (h p q : α → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hp : MemLp p 2 μ) (hq : MemLp q 2 μ)
    (hp' : (∫ t, (p t)^2 ∂μ) ≤ a^2)
    (hh : ∀ᵐ t ∂μ, |h t| ≤ ‖p t‖*‖q t‖) :
    |∫ t, h t ∂μ| ≤ a * Real.sqrt (∫ t, (q t)^2 ∂μ) := by
  have hpq : Integrable (fun t => ‖p t‖ * ‖q t‖) μ := hp.norm.integrable_mul hq.norm
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := p) (g := q)
    Real.HolderConjugate.two_two (by simpa only [ENNReal.ofReal_ofNat] using hp)
    (by simpa only [ENNReal.ofReal_ofNat] using hq)
  have hs (r : ℝ) : ‖r‖ ^ 2 = r ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hs] at hcs
  have hpa : Real.sqrt (∫ t, p t ^ 2 ∂μ) ≤ a := Real.sqrt_le_iff.mpr ⟨ha, hp'⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t, ‖h t‖ ∂μ := norm_integral_le_integral_norm h
    _ ≤ ∫ t, ‖p t‖ * ‖q t‖ ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hpq ?_
      filter_upwards [hh] with t ht
      simpa only [Real.norm_eq_abs] using ht
    _ ≤ _ := hcs.trans (mul_le_mul_of_nonneg_right hpa (Real.sqrt_nonneg _))

#print axioms cell_product

end Karman.Wake
