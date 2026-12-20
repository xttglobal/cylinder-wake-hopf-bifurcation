import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Angular and downstream lower bounds for the wake exponent -/

namespace Karman.Wake

/-- Jordan's inequality at the half-angle gives quadratic angular decay. -/
theorem wake_angle {l r θ : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : |θ| ≤ Real.pi) :
    l * r * θ ^ 2 / Real.pi ^ 2 ≤ l * (r - r * Real.cos θ) / 2 := by
  have hs : |θ| / Real.pi ≤ Real.sin (|θ| / 2) := by
    simpa using Real.mul_le_sin (x := |θ| / 2) (by positivity)
      (div_le_div_of_nonneg_right ht (by norm_num))
  have hs₂ := pow_le_pow_left₀ (by positivity) hs 2
  rw [div_pow, sq_abs, Real.sin_sq_eq_half_sub, two_mul, add_halves, Real.cos_abs] at hs₂
  calc
    _ = l * r * (θ ^ 2 / Real.pi ^ 2) := mul_div_assoc _ _ _
    _ ≤ l * r * (1 / 2 - Real.cos θ / 2) := mul_le_mul_of_nonneg_left hs₂ (mul_pos hl hr).le
    _ = _ := by ring

/-- The cutoff on the axial coordinate gives the radial part of the decay. -/
theorem wake_angle_down {l r θ T : ℝ} (hl : 0 < l) (h : r * Real.cos θ ≤ T) :
    l * (r - T) / 2 ≤ l * (r - r * Real.cos θ) / 2 :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left h r) hl.le)
    (by norm_num)

#print axioms wake_angle
#print axioms wake_angle_down

end Karman.Wake
