import Karman.IncRoot

namespace Karman.Wake

/-- The steady contribution to the signed scalar bound in `meanscalar.py`. -/
noncomputable def signedRate (n m h : ℝ) : ℝ :=
  23.49*((n+incRoot 2*0.019)*1.631*40+incRoot 2*(m+1.631*40*0.019))*4.2e-9*h

/-- Enlarge the error to its cap and round both square roots upwards. -/
theorem signed_steady (g e n m h : ℝ) (he : 0 ≤ e) (he' : e ≤ 0.019)
    (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hg : |g| ≤ 23.49*((n+Real.sqrt 2*e)*1.631*40+Real.sqrt 2*(m+1.631*40*e))*4.2e-9*h) :
    |g| ≤ signedRate n m h := by
  refine hg.trans ?_
  unfold signedRate
  have hr : 0 ≤ incRoot 2 := (Real.sqrt_nonneg _).trans (sqrt_incRoot _)
  gcongr <;> exact sqrt_incRoot _

#print axioms signed_steady

end Karman.Wake
