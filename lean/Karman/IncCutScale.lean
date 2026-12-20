import Karman.IncCutInt

/-! Fourier-normalized integrals of the scaled incident-field cutoff weights. -/

open MeasureTheory Real

namespace Karman.Wake

theorem inc_cut_scale (a : ℝ) (ha : 0 < a) :
    (∫ y : ℝ, (1 / (1 + (y * a) ^ 2)) ^ 2) / (2 * π) = 1 / (4 * a) ∧
    (∫ y : ℝ, (4 * (y * a) / (1 + (y * a) ^ 2) ^ 2) ^ 2) / (2 * π) = 1 / (2 * a) ∧
    (∫ y : ℝ, (2 * (y * a) / (1 + (y * a) ^ 2)) ^ 2) / (2 * π) = 1 / a := by
  have scale (f : ℝ → ℝ) : (∫ y : ℝ, f (y * a)) = a⁻¹ * ∫ z : ℝ, f z := by
    rw [Measure.integral_comp_mul_right, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  obtain ⟨hd, hr⟩ := inc_cut_int
  refine ⟨?_, ?_, ?_⟩
  · have hq : (∫ z : ℝ, ((1 + z ^ 2) ^ 2)⁻¹) = π / 2 := by
      simpa using potential_four (t := 1) one_pos
    simp_rw [div_pow, one_pow, one_div]
    rw [scale (fun z => ((1 + z ^ 2) ^ 2)⁻¹), hq]
    field_simp <;> norm_num
  · have h (z : ℝ) : (4 * z / (1 + z ^ 2) ^ 2) ^ 2 = 16 * z ^ 2 / (1 + z ^ 2) ^ 4 := by
      rw [div_pow, mul_pow, ← pow_mul]
      norm_num
    simp_rw [h]
    rw [scale (fun z => 16 * z ^ 2 / (1 + z ^ 2) ^ 4), hd]
    field_simp
  · have h (z : ℝ) : (2 * z / (1 + z ^ 2)) ^ 2 = 4 * (z ^ 2 / (1 + z ^ 2) ^ 2) := by
      rw [div_pow, mul_pow, mul_div_assoc]
      norm_num
    simp_rw [h]
    rw [integral_const_mul, scale (fun z => z ^ 2 / (1 + z ^ 2) ^ 2), hr]
    field_simp <;> norm_num

#print axioms inc_cut_scale

end Karman.Wake
