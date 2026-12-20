import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The substitution `s = x ^ 4` in the positive unit interval of the Schur estimate. -/

namespace Karman.Wake

open MeasureTheory Set

theorem schur_beta_substitution
    (hint : IntegrableOn (fun x : ℝ => 4 / Real.sqrt (1 - x ^ 4)) (Ioo 0 1)) :
    IntegrableOn (fun s : ℝ => 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) (Ioo 0 1) ∧
    (∫ s in Ioo (0 : ℝ) 1, 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) =
      ∫ x in Ioo (0 : ℝ) 1, 4 / Real.sqrt (1 - x ^ 4) := by
  have hm : StrictMonoOn (fun x : ℝ => x ^ 4) (Icc 0 1) :=
    fun _ hx _ _ hxy => pow_lt_pow_left₀ hxy hx.1 (by decide)
  have him : (fun x : ℝ => x ^ 4) '' Ioo 0 1 = Ioo 0 1 := by
    simpa using ContinuousOn.image_Ioo_of_strictMonoOn zero_le_one
      (continuous_id.pow 4).continuousOn hm
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t => t ^ 4) (4 * x ^ 3) (Ioo 0 1) x := by
    intro x _
    simpa using hasDerivWithinAt_pow (s := Ioo 0 1) 4 x
  have hinj := hm.injOn.mono Ioo_subset_Icc_self
  let g := fun s : ℝ => 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))
  have heq : EqOn (fun x : ℝ => |4 * x ^ 3| • g (x ^ 4))
      (fun x => 4 / Real.sqrt (1 - x ^ 4)) (Ioo 0 1) := by
    intro x hx
    have hp : (x ^ 4) ^ (0.75 : ℝ) = x ^ 3 := by
      rw [← Real.rpow_natCast_mul hx.1.le, show (↑(4 : ℕ) : ℝ) * 0.75 = ↑(3 : ℕ) by norm_num,
        Real.rpow_natCast]
    dsimp only [g]
    rw [hp, abs_of_pos (mul_pos (by norm_num) (pow_pos hx.1 3)), smul_eq_mul,
      ← mul_div_assoc, mul_one, mul_div_mul_right _ _ (pow_ne_zero 3 hx.1.ne')]
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj g
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj g
  rw [him] at hi he
  exact ⟨hi.mpr (hint.congr_fun heq.symm measurableSet_Ioo),
    he.trans (setIntegral_congr_fun measurableSet_Ioo heq)⟩

/-- Integrability of the Schur weight on the open unit interval. -/
theorem schur_beta_integrable
    (hint : IntegrableOn (fun x : ℝ => 4 / Real.sqrt (1 - x ^ 4)) (Ioo 0 1)) :
    IntegrableOn (fun s : ℝ => 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) (Ioo 0 1) :=
  (schur_beta_substitution hint).1

/-- Transfer the quartic integral bound to the Schur weight. -/
theorem schur_beta
    (hint : IntegrableOn (fun x : ℝ => 4 / Real.sqrt (1 - x ^ 4)) (Ioo 0 1))
    (h : (∫ x in Ioo (0 : ℝ) 1, 4 / Real.sqrt (1 - x ^ 4)) ≤ 6) :
    (∫ s in Ioo (0 : ℝ) 1, 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) ≤ 6 :=
  (schur_beta_substitution hint).2.le.trans h

#print axioms schur_beta_substitution
#print axioms schur_beta_integrable
#print axioms schur_beta

end Karman.Wake
