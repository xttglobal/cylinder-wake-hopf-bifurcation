import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The unit-interval contribution to the Schur estimate after substituting s = x⁴. -/

open Filter MeasureTheory

namespace Karman.Wake

/-- Squaring after clearing denominators gives a nonnegative polynomial
remainder. This keeps the sharp leading coefficient at the singular endpoint. -/
private theorem schur_unit_le (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    4 / Real.sqrt (1 - x ^ 4) ≤ 2 + 2 * (1 - x) ^ (-(1 / 2 : ℝ)) := by
  have hx0 := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hx4 : 0 < 1 - x ^ 4 := sub_pos.mpr (pow_lt_one₀ hx0.le hx.2 (by decide))
  have hs := Real.sqrt_pos.mpr hx1
  have ht : 0 < 2 - x := by linarith
  calc
    4 / Real.sqrt (1 - x ^ 4) ≤ 2 * (2 - x) / Real.sqrt (1 - x) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hx4) hs,
        ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow (2 * (2 - x)),
        Real.sq_sqrt hx1.le, Real.sq_sqrt hx4.le, ← sub_nonneg]
      calc
        0 ≤ 4 * x ^ 2 * (1 - x) ^ 2 * (1 + x + x * (1 - x)) := by positivity
        _ = _ := by ring
    _ ≤ 2 * (1 + Real.sqrt (1 - x)) / Real.sqrt (1 - x) := by
      apply div_le_div_of_nonneg_right _ hs.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith [Real.le_sqrt_self_iff.mpr (show 1 - x ≤ 1 by linarith)]
    _ = _ := by
      rw [Real.rpow_neg hx1.le, ← Real.sqrt_eq_rpow]
      field_simp
      <;> ring

private theorem schur_unit_power :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have hp : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa only [sub_self, sub_zero] using (hp.comp_sub_left 1).symm

private theorem schur_unit_majorant :
    IntegrableOn (fun x : ℝ => 2 + 2 * (1 - x) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact intervalIntegrable_const.add (schur_unit_power.const_mul 2)

theorem schur_unit_integrable :
    IntegrableOn (fun x : ℝ => 4 / Real.sqrt (1 - x ^ 4)) (Set.Ioo 0 1) := by
  refine Integrable.mono_nonneg schur_unit_majorant ?_ ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact Eventually.of_forall fun x => by positivity
  · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall schur_unit_le)

#print axioms schur_unit_integrable

theorem schur_unit :
    (∫ x in Set.Ioo (0 : ℝ) 1, 4 / Real.sqrt (1 - x ^ 4)) ≤ 6 := by
  refine (setIntegral_mono_on schur_unit_integrable schur_unit_majorant
    measurableSet_Ioo schur_unit_le).trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const (schur_unit_power.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) 1,
    sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)),
    Real.one_rpow, Real.zero_rpow (by norm_num), smul_eq_mul]
  norm_num

#print axioms schur_unit

end Karman.Wake
