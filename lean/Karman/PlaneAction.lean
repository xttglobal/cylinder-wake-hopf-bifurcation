import Karman.MeanRotate

/-! # Plane field contribution to the rotated mean output -/

namespace Karman.Wake

/-- Combine the trace and three volume bounds. The decomposition and the
individual physical estimates are hypotheses. The parameter `p` already
includes the square root in the volume estimate. -/
theorem plane_action (v : ℂ) (x q z p : ℝ)
    (data : ∃ i j k r : ℂ, v = i+j+k+r ∧
      ‖i‖ ≤ 2*(2.32*0.000005893)*(2.32*x)*z ∧
      ‖j‖ ≤ (q*0.00003467)*(q*x)*0.00000580 ∧
      ‖k‖ ≤ (q*x)*p*0.00002262 ∧
      ‖r‖ ≤ (q*0.00003467)*(q*x)*0.00002262) :
    ‖rotate v‖ ≤ 1000000*1.006057*(2*2.32^2*z*0.000005893+
      (q*q*(0.00003467*0.00000580+0.00003467*0.00002262)+q*p*0.00002262))*x := by
  obtain ⟨i, j, k, r, rfl, hi, hj, hk, hr⟩ := data
  have hij := (norm_add_le i j).trans (add_le_add hi hj)
  have hijk := (norm_add_le (i+j) k).trans (add_le_add hij hk)
  have h := (norm_add_le (i+j+k) r).trans (add_le_add hijk hr)
  rw [rotate_norm]
  calc
    _ ≤ 1000000 * 1.006057 * ‖i+j+k+r‖ :=
      mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left h
      (by norm_num : (0 : ℝ) ≤ 1000000 * 1.006057)).trans_eq (by ring)

#print axioms plane_action

end Karman.Wake
