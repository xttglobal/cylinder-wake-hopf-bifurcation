import Karman.SchurUnit

/-! A sharper unit-interval Schur bound, keeping both powers of the endpoint distance. -/

open MeasureTheory

namespace Karman.Wake

-- Keep the first majorant from Karman/SchurUnit.lean through the integration.
private theorem schur_sharp_le (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    4 / Real.sqrt (1 - x ^ 4) ≤
      2 * ((1 - x) ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (1 / 2 : ℝ)) := by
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
    _ = _ := by
      rw [Real.rpow_neg hx1.le, ← Real.sqrt_eq_rpow]
      field_simp
      nlinarith [Real.sq_sqrt hx1.le]

private theorem schur_sharp_power (p : ℝ) (hp : -1 < p) :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ p) volume 0 1 := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  simpa only [sub_self, sub_zero] using (h.comp_sub_left 1).symm

theorem schur_sharp :
    (∫ x in Set.Ioo (0 : ℝ) 1, 4 / Real.sqrt (1 - x ^ 4)) ≤ 5.5 := by
  have hn := schur_sharp_power (-(1 / 2 : ℝ)) (by norm_num)
  have hp := schur_sharp_power (1 / 2 : ℝ) (by norm_num)
  have hm := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((hn.add hp).const_mul 2)
  refine (setIntegral_mono_on schur_unit_integrable hm measurableSet_Ioo schur_sharp_le).trans ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hn hp,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) 1,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (1 / 2 : ℝ)) 1,
    sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.zero_rpow (by norm_num),
    Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

#print axioms schur_sharp

end Karman.Wake
