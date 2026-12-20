import Karman.CurlProduct

namespace Karman.Wake
open MeasureTheory

/-- Bound the curl product by the measured overlap of the two squared field norms. -/
theorem overlap_curl {α : Type} [MeasurableSpace α] (μ : Measure α)
    (a b c d : α → ℂ) (A B : α → ℝ) (p t : ℝ)
    (ha : ∀ᵐ x ∂μ, A x = ‖a x‖^2 + ‖b x‖^2)
    (hb : ∀ᵐ x ∂μ, B x = ‖c x‖^2 + ‖d x‖^2)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hp : Real.sqrt (∫ x, A x * B x ∂μ) ≤ p)
    (ht : t^2 = ∫ x, ‖a x * d x - b x * c x‖^2 ∂μ) : t ≤ p := by
  have hAB : Integrable (fun x => A x * B x) μ := hA.integrable_mul hB
  refine (le_abs_self t).trans (le_trans ?_ hp)
  rw [← Real.sqrt_sq_eq_abs, ht]
  apply Real.sqrt_le_sqrt
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hAB ?_
  filter_upwards [ha, hb] with x hax hbx
  change ‖a x * d x - b x * c x‖ ^ 2 ≤ A x * B x
  rw [hax, hbx, sq_add_sq_mul_sq_add_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [Complex.norm_mul, Complex.norm_mul]
  exact le_add_of_nonneg_left (sq_nonneg _)

#print axioms overlap_curl

end Karman.Wake
