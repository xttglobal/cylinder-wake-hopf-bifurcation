import Karman.IncRoot

namespace Karman.Wake

/-- Transfer the high-frequency tests in `incscalar.py` to the bound on `H`. -/
theorem inc_high (l H : ℝ) (hl : 23.44 ≤ l)
    (h : H^2 ≤ 11*1.62^2/(4*Real.sqrt (Real.pi*l)))
    (hs : (8.58:ℝ)^2 < 3.14159*23.44)
    (hc : incRoot (11*1.62^2/(4*8.58)) + 0.08 < 1.01) : H + 0.08 < 1.01 := by
  have hpi : 3.14159 ≤ Real.pi :=
    le_trans (by norm_num : (3.14159:ℝ) ≤ 3.141592) Real.pi_gt_d6.le
  have hden : 8.58 ≤ Real.sqrt (Real.pi*l) := by
    refine Real.le_sqrt_of_sq_le (hs.le.trans ?_)
    gcongr
  refine lt_of_le_of_lt (add_le_add_left ?_ _) hc
  refine le_trans (Real.le_sqrt_of_sq_le (h.trans ?_)) (sqrt_incRoot _)
  gcongr

#print axioms inc_high

end Karman.Wake
