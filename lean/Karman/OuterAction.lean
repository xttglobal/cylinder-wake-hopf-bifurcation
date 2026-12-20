import Karman.MeanRotate

/-!
# Exterior contribution to the mean output

The trace at radius 1600 and the three strain terms are bounded separately
in the hypothesis. Their sum gives the coefficient per unit exterior supremum.
-/

namespace Karman.Wake

theorem outer_action (v : ℂ) (x : ℝ)
    (data : ∃ i j k r : ℂ, v = i+j+k+r ∧
      ‖i‖ ≤ 2*(2.32*0.000005893)*(0.00003157*x) ∧
      ‖j‖ ≤ 0.00003467/0.186*(0.00000580*x) ∧
      ‖k‖ ≤ 0.00002262*(0.00000351*x) ∧
      ‖r‖ ≤ 0.00003467/0.186*(0.00002262*x)) :
    ‖v‖ ≤ (2*2.32*0.00003157*0.000005893+0.00003467*0.00000580/0.186+
      0.00002262*0.00000351+0.00003467*0.00002262/0.186)*x := by
  obtain ⟨i, j, k, r, rfl, hi, hj, hk, hr⟩ := data
  have hij := norm_add_le_of_le hi hj
  refine (norm_add_le_of_le (norm_add_le_of_le hij hk) hr).trans_eq ?_
  ring

#print axioms outer_action

end Karman.Wake
