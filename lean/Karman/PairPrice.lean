import Karman.PairData

namespace Karman.Wake

/-- Normalize the slope variation and combine it with the rounding and Cauchy errors. -/
theorem pair_price (s t : ℂ) (hd : Differentiable ℂ (pairModel s))
    (hv : ‖deriv (pairModel s) t - pairSlope‖ ≤ pairVariation) (hc : pairRadius < 0.000078) :
    ‖deriv (fun z => pairModel s z / T0) t - pairD‖ + pairError / T0 / (1 - 0.00402) < 0.000078 := by
  have hT : 0 < T0 := by
    rw [T0, Rat.cast_pos]
    decide +kernel
  have hvar : ‖deriv (pairModel s) t / T0 - pairSlope / T0‖ ≤ pairVariation / T0 := by
    rw [← sub_div, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    exact div_le_div_of_nonneg_right hv hT.le
  have hf : ‖pairSlope / T0 - pairD‖ ≤
      ((⌊10 ^ 25 * ‖pairSlope / T0 - pairD‖⌋ : ℝ) + 1) / 10 ^ 25 := by
    rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 10) _), mul_comm]
    exact (Int.lt_floor_add_one _).le
  rw [((hd t).hasDerivAt.div_const (T0 : ℂ)).deriv]
  refine lt_of_le_of_lt ?_ hc
  refine (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (pairSlope / T0) _).trans
    (add_le_add hvar hf)) le_rfl).trans_eq ?_
  rw [pairRadius, add_div pairVariation, div_right_comm pairError T0,
    add_comm (pairVariation / T0), add_assoc]

#print axioms pair_price

end Karman.Wake
