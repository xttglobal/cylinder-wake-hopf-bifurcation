import Karman.IncRoot

namespace Karman.Wake

/-- Transfer the squared plane trace estimate to the rounded bound in
`incscalar.py` using the incident mass and gradient bounds. -/
theorem plane_trace (t a g : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2.5e-7) (hg : g ≤ 3.2e-7)
    (h : t^2 ≤ 2*a*g) : t ≤ incRoot (2*2.5e-7*3.2e-7) := by
  refine (Real.le_sqrt_of_sq_le h).trans ((Real.sqrt_le_sqrt ?_).trans (sqrt_incRoot _))
  exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left ha' (by norm_num)) hg
    (mul_nonneg (by norm_num) ha) (by norm_num)

#print axioms plane_trace

end Karman.Wake
