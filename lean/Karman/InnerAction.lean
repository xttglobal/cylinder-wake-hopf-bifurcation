import Karman.MeanRotate

/-!
# Inner contribution to the mean output

The measured change, primal and adjoint remainders, and their cross term
each require a separate estimate against the inner energy `x`.
-/

namespace Karman.Wake

theorem inner_action (v : ℂ) (x q e : ℝ)
    (data : ∃ i j k r : ℂ, v = i+j+k+r ∧ ‖i‖ ≤ e*x ∧
      ‖j‖ ≤ 0.000005893*((0.470+q*0.1982)*x) ∧ ‖k‖ ≤ 0.000006412*(1.729*x) ∧
      ‖r‖ ≤ 0.00003467*(0.00002262*(12*x))) :
    ‖v‖ ≤ (e+0.000005893*(0.470+q*0.1982)+0.000006412*1.729+12*0.00003467*0.00002262)*x := by
  obtain ⟨i, j, k, r, rfl, hi, hj, hk, hr⟩ := data
  have hij := (norm_add_le i j).trans (add_le_add hi hj)
  have hijk := (norm_add_le (i+j) k).trans (add_le_add hij hk)
  exact (norm_add_le (i+j+k) r).trans ((add_le_add hijk hr).trans_eq (by ring))

#print axioms inner_action

end Karman.Wake
