import Mathlib.Analysis.SpecialFunctions.Exp

namespace Karman.Wake

/-- A rational upper bound for the radial weight at a nonnegative cell endpoint. -/
theorem compact_exp (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-2 * x) ≤ 1 / (1 + x / 32) ^ 64 := by
  have hpos : 0 < 1 + x / 32 := by positivity
  have hle : 1 + x / 32 ≤ Real.exp (x / 32) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  rw [neg_mul, Real.exp_neg, one_div]
  apply inv_anti₀ (pow_pos hpos 64)
  rw [show 2 * x = (64 : ℕ) * (x / 32) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ hpos.le hle 64

#print axioms compact_exp

end Karman.Wake
