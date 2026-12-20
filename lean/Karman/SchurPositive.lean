import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The positive tail of the Schur integral -/

open MeasureTheory Set

namespace Karman.Wake

/-- Inversion exchanges the two positive intervals. Its Jacobian leaves the
Schur density unchanged after switching the sign of the difference from one. -/
theorem schur_positive_substitution
    (hint : IntegrableOn (fun s : ℝ => 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) (Ioo 0 1)) :
    IntegrableOn (fun s : ℝ => 1 / (Real.sqrt (s - 1) * s ^ (0.75 : ℝ))) (Ioi 1) ∧
    (∫ s in Ioi (1 : ℝ), 1 / (Real.sqrt (s - 1) * s ^ (0.75 : ℝ))) =
      ∫ s in Ioo (0 : ℝ) 1, 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ)) := by
  have himage : (fun x : ℝ => x⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact one_lt_inv_iff₀.mpr hx
    · intro hy
      exact ⟨y⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hy), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => s⁻¹) (-(x ^ 2)⁻¹) (Ioo 0 1) x :=
    fun _ hx => hasDerivWithinAt_inv hx.1.ne' _
  have heq : EqOn
      (fun x : ℝ => |-(x ^ 2)⁻¹| • (1 / (Real.sqrt (x⁻¹ - 1) * x⁻¹ ^ (0.75 : ℝ))))
      (fun x : ℝ => 1 / (Real.sqrt (1 - x) * x ^ (0.75 : ℝ))) (Ioo 0 1) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hsub : x⁻¹ - 1 = (1 - x) / x := by rw [sub_div, one_div, div_self hx0.ne']
    have hp : Real.sqrt x * x ^ (0.75 : ℝ) * x ^ (0.75 : ℝ) = x ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
        show (1 / 2 : ℝ) + 0.75 + 0.75 = 2 by norm_num, Real.rpow_two]
    dsimp only
    rw [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x)), hsub,
      Real.sqrt_div hx1.le, Real.inv_rpow hx0.le, ← hp]
    field_simp
  rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul
      (f' := fun x => -(x ^ 2)⁻¹) measurableSet_Ioo hd inv_injective.injOn,
    integral_image_eq_integral_abs_deriv_smul
      (f' := fun x => -(x ^ 2)⁻¹) measurableSet_Ioo hd inv_injective.injOn]
  exact ⟨hint.congr_fun heq.symm measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo heq⟩

theorem schur_positive_integrable
    (hint : IntegrableOn (fun s : ℝ => 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) (Ioo 0 1)) :
    IntegrableOn (fun s : ℝ => 1 / (Real.sqrt (s - 1) * s ^ (0.75 : ℝ))) (Ioi 1) :=
  (schur_positive_substitution hint).1

theorem schur_positive
    (hint : IntegrableOn (fun s : ℝ => 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) (Ioo 0 1))
    (h : (∫ s in Ioo (0 : ℝ) 1, 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) ≤ 6) :
    (∫ s in Ioi (1 : ℝ), 1 / (Real.sqrt (s - 1) * s ^ (0.75 : ℝ))) ≤ 6 :=
  (schur_positive_substitution hint).2.trans_le h

#print axioms schur_positive_substitution
#print axioms schur_positive_integrable
#print axioms schur_positive

end Karman.Wake
