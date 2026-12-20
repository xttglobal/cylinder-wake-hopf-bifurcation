import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Karman.Wake
open MeasureTheory Filter

/-- Bound the curl product in L² by the L⁴ bounds on the two vector fields. -/
theorem curl_product {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (a b c d p : α → ℂ) (A B : α → ℝ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ∀ᵐ t ∂μ, A t = ‖a t‖^2 + ‖b t‖^2) (hb : ∀ᵐ t ∂μ, B t = ‖c t‖^2 + ‖d t‖^2)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h1 : (∫ t, A t ^ 2 ∂μ) ≤ x^4) (h2 : (∫ t, B t ^ 2 ∂μ) ≤ y^4)
    (hp : ∀ᵐ t ∂μ, p t = a t * d t - b t * c t)
    (hz : z^2 = ∫ t, ‖p t‖^2 ∂μ) : z ≤ x*y := by
  have hAB : Integrable (fun t => ‖A t‖ * ‖B t‖) μ := hA.norm.integrable_mul hB.norm
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := A) (g := B)
    Real.HolderConjugate.two_two (by simpa only [ENNReal.ofReal_ofNat] using hA)
    (by simpa only [ENNReal.ofReal_ofNat] using hB)
  have hs (r : ℝ) : ‖r‖ ^ 2 = r ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hs] at hcs
  have hAx : Real.sqrt (∫ t, A t ^ 2 ∂μ) ≤ x^2 :=
    Real.sqrt_le_iff.mpr ⟨sq_nonneg x, by rw [← pow_mul]; exact h1⟩
  have hBy : Real.sqrt (∫ t, B t ^ 2 ∂μ) ≤ y^2 :=
    Real.sqrt_le_iff.mpr ⟨sq_nonneg y, by rw [← pow_mul]; exact h2⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hx hy)
  rw [hz, mul_pow]
  calc
    _ ≤ ∫ t, ‖A t‖ * ‖B t‖ ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun t => sq_nonneg _) hAB ?_
      filter_upwards [ha, hb, hp] with t hat hbt hpt
      change ‖p t‖ ^ 2 ≤ ‖A t‖ * ‖B t‖
      rw [← norm_mul, Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      rw [hat, hbt, hpt, sq_add_sq_mul_sq_add_sq]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      rw [Complex.norm_mul, Complex.norm_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := hcs.trans (mul_le_mul hAx hBy (Real.sqrt_nonneg _) (sq_nonneg x))

#print axioms curl_product

end Karman.Wake
