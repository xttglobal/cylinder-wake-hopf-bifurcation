import Karman.Response

/-!
# Rotated mean tail

The phase factor has unit norm. Only the conversion to millionths
changes the magnitude of the three contributions to the mean tail.
-/

namespace Karman.Wake

theorem rotate_norm (x : ℂ) : ‖rotate x‖ = 1000000 * ‖x‖ := by
  let m := Real.sqrt (0.01336003^2 + 0.00066265^2)
  let γ : ℂ := ⟨0.01336003/m,-0.00066265/m⟩
  have hγ : ‖γ‖ = 1 := by
    have hm2 : m ^ 2 = 0.01336003^2 + 0.00066265^2 := Real.sq_sqrt (by norm_num)
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    dsimp only [γ]
    rw [div_pow, div_pow, neg_sq, ← add_div, hm2, div_self (by norm_num), Real.sqrt_one]
  change ‖γ * (1000000 * x)‖ = _
  rw [Complex.norm_mul, hγ, one_mul, Complex.norm_mul, Complex.norm_ofNat]

theorem rotate_tail {x t i o : ℂ} {T I O : ℝ} (h : x = t+i+o)
    (ht : ‖t‖ ≤ T) (hi : ‖i‖ ≤ I*0.019) (ho : ‖o‖ ≤ O*0.35*1.85)
    (hr : T+I*0.019+O*0.35*1.85 < 0.000000416094) :
    ‖rotate x‖ ≤ 0.4161 := by
  have hx : ‖x‖ ≤ 0.000000416094 := by
    rw [h]
    exact (norm_add_le (t + i) o).trans
      ((add_le_add ((norm_add_le t i).trans (add_le_add ht hi)) ho).trans hr.le)
  rw [rotate_norm]
  exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 1000000)).trans (by norm_num)

#print axioms rotate_norm
#print axioms rotate_tail

end Karman.Wake
