import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- Transfer the full signed scalar error bound to a coordinate in millionths.
The exterior estimate uses the actual size `m`, bounded by the box radius. -/
theorem signed_coord (s t r g o v e b d w p q m c z : ℝ)
    (hs : |s-v| ≤ e) (ht : |t| ≤ b) (hr : |r| ≤ d*0.019) (hg : |g| ≤ w)
    (ho : |o| ≤ (p+3.01e-12)*(m+0.01330)+q) (hp : 0 ≤ p) (hm : m ≤ 1.85)
    (h : |v-c|+e+b+d*0.019+w+((p+3.01e-12)*(1.85+0.01330)+q) < z) :
    |1000000*(s+t+r+g+o)-1000000*c| ≤ 1000000*z := by
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ p + 3.01e-12 by linarith only [hp])
  have hv := abs_le.mp (le_refl |v-c|)
  apply abs_le.mpr
  constructor
  · linarith only [h, hmul, hv.1, (abs_le.mp hs).1, (abs_le.mp ht).1, (abs_le.mp hr).1,
      (abs_le.mp hg).1, (abs_le.mp ho).1]
  · linarith only [h, hmul, hv.2, (abs_le.mp hs).2, (abs_le.mp ht).2, (abs_le.mp hr).2,
      (abs_le.mp hg).2, (abs_le.mp ho).2]

#print axioms signed_coord

end Karman.Wake
