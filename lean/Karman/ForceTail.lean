import Karman.IncRoot

namespace Karman.Wake

/-- Combine the linear and quadratic exterior contributions in the fixed
force estimate of `incscalar.py`, using the common radius bound `d`. -/
theorem force_tail (z m d : ℝ) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (data : ∃ x y r : ℝ, z = x+y ∧ 0 ≤ r ∧ r ≤ d ∧
      |x| ≤ 0.01/1600*m*r ∧ |y| ≤ 0.01/1600*r^2/2) :
    |z| ≤ 0.01/1600*(m*d+d*d/2) := by
  obtain ⟨x, y, r, rfl, hr, hrd, hx, hy⟩ := data
  calc
    |x+y| ≤ |x| + |y| := abs_add_le _ _
    _ ≤ 0.01/1600*m*r + 0.01/1600*r^2/2 := add_le_add hx hy
    _ = 0.01/1600*(m*r+r*r/2) := by ring
    _ ≤ 0.01/1600*(m*d+d*d/2) := by gcongr

#print axioms force_tail

end Karman.Wake
