import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Filter MeasureTheory

namespace Karman.Wake

/-- Radial integral of the squared inverse quadratic kernel. -/
theorem radius_int (K : ℝ) (hK : 0 < K) :
    (∫ r in Set.Ioi (0 : ℝ), r * (1 / (r^2 + K^2)^2)) = 1 / (2 * K^2) := by
  have hd (r : ℝ) (_hr : r ∈ Set.Ici (0 : ℝ)) :
      HasDerivAt (fun x : ℝ => -1 / (2 * (x^2 + K^2))) (r * (1 / (r^2 + K^2)^2)) r := by
    have hpos : 0 < r^2 + K^2 := by positivity
    convert! (hasDerivAt_const r (-1 : ℝ)).fun_div
      (((hasDerivAt_pow 2 r).add_const (K^2)).const_mul 2)
      (ne_of_gt (mul_pos two_pos hpos)) using 1
    norm_num <;> field_simp <;> ring
  have htop : Tendsto (fun r : ℝ => 2 * (r^2 + K^2)) atTop atTop :=
    Tendsto.const_mul_atTop two_pos
      (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (by decide : 2 ≠ (0 : ℕ))))
  have hnonneg (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) : 0 ≤ r * (1 / (r^2 + K^2)^2) :=
    mul_nonneg (le_of_lt hr) (by positivity)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnonneg (htop.const_div_atTop (-1))]
  simp [neg_div]

#print axioms radius_int

end Karman.Wake
