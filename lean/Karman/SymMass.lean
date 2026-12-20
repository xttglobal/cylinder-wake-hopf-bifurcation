import Karman.SymStress
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Karman.Wake
open MeasureTheory Filter

/-- Integrate the symmetric stress bound using the fourth moments of both fields. -/
theorem sym_mass {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (a b c d : α → ℂ) (A B C : α → ℝ) (x y : ℝ)
    (ha : ∀ᵐ t ∂μ, A t = ‖a t‖^2 + ‖b t‖^2)
    (hb : ∀ᵐ t ∂μ, B t = ‖c t‖^2 + ‖d t‖^2)
    (hc : ∀ᵐ t ∂μ, C t = 2 * (‖a t*c t-b t*d t‖^2 + ‖a t*d t+b t*c t‖^2))
    (hi : MeasureTheory.Integrable C μ) (hA : MeasureTheory.MemLp A 2 μ)
    (hB : MeasureTheory.MemLp B 2 μ)
    (hx : (∫ t, A t ^ 2 ∂μ) ≤ x^4) (hy : (∫ t, B t ^ 2 ∂μ) ≤ y^4) :
    (∫ t, C t ∂μ) ≤ 4 * (x * y)^2 := by
  have hA0 : 0 ≤ᵐ[μ] A := by
    filter_upwards [ha] with t ht
    change 0 ≤ A t
    rw [ht]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB0 : 0 ≤ᵐ[μ] B := by
    filter_upwards [hb] with t ht
    change 0 ≤ B t
    rw [ht]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  -- The p = q = 2 specialization also appears in
  -- ../quintic/inputs/openai-math/lean/ComparatorChallenges/HardSphere.lean.
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hA0 hB0
    (by simpa only [ENNReal.ofReal_ofNat] using hA)
    (by simpa only [ENNReal.ofReal_ofNat] using hB)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hAx : Real.sqrt (∫ t, A t ^ 2 ∂μ) ≤ x^2 :=
    Real.sqrt_le_iff.mpr ⟨sq_nonneg x, by rw [← pow_mul]; exact hx⟩
  have hBy : Real.sqrt (∫ t, B t ^ 2 ∂μ) ≤ y^2 :=
    Real.sqrt_le_iff.mpr ⟨sq_nonneg y, by rw [← pow_mul]; exact hy⟩
  have hAB : Integrable (fun t => A t * B t) μ := hA.integrable_mul hB
  calc
    _ ≤ ∫ t, 4 * (A t * B t) ∂μ := by
      refine integral_mono_ae hi (hAB.const_mul 4) ?_
      filter_upwards [ha, hb, hc] with t hat hbt hct
      change C t ≤ 4 * (A t * B t)
      rw [hat, hbt, hct, ← mul_assoc]
      exact sym_stress (a t) (b t) (c t) (d t)
    _ ≤ _ := by
      rw [integral_const_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul hAx hBy (Real.sqrt_nonneg _) (sq_nonneg x))) (by norm_num)

#print axioms sym_mass

end Karman.Wake
