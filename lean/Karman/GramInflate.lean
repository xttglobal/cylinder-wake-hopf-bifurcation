import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- The final inflation absorbs the rounding bounds on the squared Gram
error and its square root. -/
theorem gram_inflate (x f r e : ℝ) (hx : 0 ≤ x) (hf : x ≤ 1.00000000000001 * f)
    (hr : Real.sqrt f ≤ 1.00000000000001 * r)
    (he : 1.00000000000099 * r ≤ 1.00000000000001 * e) :
    0 ≤ e ∧ x ≤ e ^ 2 := by
  have hf₀ : 0 ≤ f := by linarith only [hx, hf]
  apply Real.sqrt_le_iff.mp
  calc
    Real.sqrt x ≤ 1.00000000000001 * Real.sqrt f := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · linarith only [Real.sqrt_nonneg f]
      · rw [mul_pow, Real.sq_sqrt hf₀]
        linarith only [hf, hf₀]
    _ ≤ e := by linarith only [hr, he, Real.sqrt_nonneg f]

#print axioms gram_inflate

end Karman.Wake
