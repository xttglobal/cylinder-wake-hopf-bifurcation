import Karman.IncRoot

namespace Karman.Wake

/-- Combine the exterior incident terms in `incscalar.py` using the amplitude
and trace bounds, with a single allowance for the remainder. -/
theorem plane_out (i m : ℝ) (hm : 0 ≤ m)
    (data : ∃ a t x y u v c : ℝ, i = x+y+u+v+c ∧ a ≤ 2.5e-7 ∧
      t ≤ incRoot (2*2.5e-7*3.2e-7) ∧ |x| ≤ 2*m*5.8e-6*a ∧
      |y| ≤ 2*m*0.00003157*t ∧ |u| ≤ 23.49*0.053*0.01*a ∧
      |v| ≤ 23.49*0.053*2*0.00001*101*t ∧ |c| ≤ 1e-15) :
    |i| ≤ 2*m*(5.8e-6*2.5e-7+0.00003157*incRoot (2*2.5e-7*3.2e-7))+
      23.49*0.053*(0.01*2.5e-7+2*0.00001*101*incRoot (2*2.5e-7*3.2e-7))+1e-15 := by
  obtain ⟨a, t, x, y, u, v, c, rfl, ha, ht, hx, hy, hu, hv, hc⟩ := data
  calc
    |x+y+u+v+c| ≤ |x|+|y|+|u|+|v|+|c| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    _ ≤ 2*m*5.8e-6*a + 2*m*0.00003157*t + 23.49*0.053*0.01*a +
        23.49*0.053*2*0.00001*101*t + 1e-15 :=
      add_le_add (add_le_add (add_le_add (add_le_add hx hy) hu) hv) hc
    _ ≤ _ := by
      simp only [mul_add, ← mul_assoc, ← add_assoc]
      gcongr

#print axioms plane_out

end Karman.Wake
