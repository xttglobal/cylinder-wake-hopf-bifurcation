import Karman.MeanRotate

/-!
# Trial contribution to the mean output

The seven component estimates are hypotheses. The parameter `mz` denotes
the combined mass and scaled curl bound, including the square root.
-/

namespace Karman.Wake

theorem trial_action (v : ℂ) (q h mp mz : ℝ)
    (data : ∃ i j k r s t u : ℂ, v = i+j+k+r+s+t+u ∧
      ‖i‖ ≤ 0.04793*h ∧ ‖j‖ ≤ 0.001*((0.00003467+0.000005893)/0.186)*0.00000580 ∧
      ‖k‖ ≤ 0.001*(0.00002262+0.000006412)*0.00000351 ∧
      ‖r‖ ≤ 0.000005893*mz ∧ ‖s‖ ≤ 0.000006412*mp ∧
      ‖t‖ ≤ 0.00003467*(0.00002262*(q*0.04793)) ∧
      ‖u‖ ≤ 0.00003467/0.186*(0.00002262*0.001)) :
    ‖v‖ ≤ 0.04793*h+0.001*((0.00003467+0.000005893)*0.00000580/0.186+
      (0.00002262+0.000006412)*0.00000351)+(0.000005893*mz+0.000006412*mp)+
      0.00003467*0.00002262*(q*0.04793+0.001/0.186) := by
  obtain ⟨i, j, k, r, s, t, u, rfl, hi, hj, hk, hr, hs, ht, hu⟩ := data
  have pair {x y : ℂ} {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) :
      ‖x+y‖ ≤ X+Y := (norm_add_le x y).trans (add_le_add hx hy)
  have fixed := pair (pair hi hj) hk
  have linear := pair (pair fixed hr) hs
  exact (pair (pair linear ht) hu).trans_eq (by ring)

#print axioms trial_action

end Karman.Wake
