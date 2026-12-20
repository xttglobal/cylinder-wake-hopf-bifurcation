import Karman.JetData
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Karman.Wake
open JetData

/-- The mass perturbation and its adjoint each cost one embedding bound
when the mass norm of the corresponding trial is already known. -/
theorem mass_change {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (L M : E →L[ℂ] E) (ι : E →ₗ[ℂ] F) (u z : E) (t : ℂ) (a b c : ℝ)
    (hc : 0 < c) (ht : ‖t‖ ≤ 1)
    (hi : ∀ x, ‖ι x‖ ≤ ‖x‖ / c)
    (hm : ∀ x y, inner ℂ y (M x) = (T0 : ℂ) * inner ℂ (ι y) (ι x))
    (ha : ‖ι u‖ ≤ a) (hb : ‖ι z‖ ≤ b) :
    ‖(L + t • M) u - L u‖ ≤ T0 * a / c ∧
    ‖ContinuousLinearMap.adjoint (L + t • M) z - ContinuousLinearMap.adjoint L z‖ ≤ T0 * b / c := by
  have hT : 0 ≤ T0 := by
    rw [T0, Rat.cast_nonneg]
    decide +kernel
  have shift (x y : E) :
      ‖inner ℂ y ((L + t • M) x - L x)‖ = ‖t‖ * (T0 * ‖inner ℂ (ι y) (ι x)‖) := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, add_sub_cancel_left,
      inner_smul_right, hm, norm_mul, norm_mul, Complex.norm_of_nonneg hT]
  have bound (x y : E) (r : ℝ) (hx : ‖ι x‖ ≤ r)
      (he : ‖inner ℂ y y‖ = ‖t‖ * (T0 * ‖inner ℂ (ι y) (ι x)‖)) : ‖y‖ ≤ T0 * r / c := by
    by_cases hy : y = 0
    · rw [hy, norm_zero]
      exact div_nonneg (mul_nonneg hT ((norm_nonneg _).trans hx)) hc.le
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
    rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at he
    calc
      ‖y‖ * ‖y‖ = _ := he
      _ ≤ T0 * ‖inner ℂ (ι y) (ι x)‖ := mul_le_of_le_one_left (mul_nonneg hT (norm_nonneg _)) ht
      _ ≤ T0 * (‖y‖ / c * r) := mul_le_mul_of_nonneg_left
        ((norm_inner_le_norm _ _).trans (mul_le_mul (hi y) hx (norm_nonneg _)
          (div_nonneg (norm_nonneg _) hc.le))) hT
      _ = ‖y‖ * (T0 * r / c) := by
        rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc, mul_left_comm]
  refine ⟨bound u _ a ha (shift u _), bound z _ b hb ?_⟩
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ← inner_sub_right, shift, norm_inner_symm]

#print axioms mass_change

end Karman.Wake
