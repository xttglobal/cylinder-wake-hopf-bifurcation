import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace Karman.Wake

/-- Bound both incident source terms using a common upper bound for √2
and the error bounds in `incscalar.py`, lines 77–78. -/
theorem inc_source (l s r t p q z w f d : ℝ)
    (hl : 0 ≤ l) (hl' : l ≤ 23.49)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z) (hf : 0 ≤ f)
    (hs : s ≤ l/Real.sqrt 2 * (p*z+w/2))
    (hr : r ≤ l/Real.sqrt 2 * (q*f+f^2/2))
    (hw : 0 ≤ w) (hz' : z ≤ 0.000071) (hw' : w ≤ 1.32e-8)
    (hf' : f ≤ d) (ht : Real.sqrt 2 ≤ t) :
    s ≤ 23.49*t/2*(p*0.000071+1.32e-8/2) ∧ r ≤ 23.49*t/2*(q*d+d*d/2) := by
  have hscale : l / Real.sqrt 2 = l * Real.sqrt 2 / 2 := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  have ht₀ := (Real.sqrt_nonneg _).trans ht
  have hd := hf.trans hf'
  rw [hscale] at hs hr
  rw [sq] at hr
  exact ⟨hs.trans (by gcongr), hr.trans (by gcongr)⟩

#print axioms inc_source

end Karman.Wake
