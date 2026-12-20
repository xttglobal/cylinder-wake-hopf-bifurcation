import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- For either coordinate of the changed mean, combine the fixed, dual,
steady, exterior and incident errors using the total in millionths
from `incscalar.py`, lines 124–151. -/
theorem changed_coord (f r g o i b d w p t m z : ℝ)
    (hf : |f| ≤ b) (hr : |r| ≤ d*0.0026) (hg : |g| ≤ w*0.0026)
    (ho : |o| ≤ (p+3.01e-12)*m) (hi : |i| ≤ t+1e-15) (hp : 0 ≤ p) (hm : m ≤ 0.44)
    (h : (b+d*0.0026+w*0.0026+(p+3.01e-12)*0.44+t+1e-15)*1000000 < z) :
    |1000000*(f+r+g+o+i)| ≤ z := by
  have hx := mul_le_mul_of_nonneg_left hm (show 0 ≤ p + 3.01e-12 by linarith only [hp])
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [h, hx, (abs_le.mp hf).1, (abs_le.mp hr).1, (abs_le.mp hg).1,
      (abs_le.mp ho).1, (abs_le.mp hi).1]
  · linarith only [h, hx, (abs_le.mp hf).2, (abs_le.mp hr).2, (abs_le.mp hg).2,
      (abs_le.mp ho).2, (abs_le.mp hi).2]

#print axioms changed_coord

end Karman.Wake
