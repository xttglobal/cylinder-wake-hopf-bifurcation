import Karman.GridPair
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Combine the quadrature discrepancy with the computed pairing error.
The additive floor is charged only once. -/
theorem grid_fee {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x y : E) (a b : F) (r v : ℝ) (z : ℂ) (eps : ℝ)
    (h : ∀ c : ℂ, |‖x + c • y‖ ^ 2 - ‖a + c • b‖ ^ 2| ≤ eps * ‖a + c • b‖ ^ 2)
    (hy : |‖y‖ ^ 2 - ‖b‖ ^ 2| ≤ eps * ‖b‖ ^ 2)
    (he : 0 ≤ eps) (he' : eps ≤ 2e-12)
    (ha : ‖a‖ ≤ 1.000000001*r) (hb : ‖b‖ ≤ 1.000000001*v)
    (hz : ‖inner ℂ a b - z‖ ≤ 9.99e-9 * ‖a‖ * ‖b‖ + 1/10^140) :
    ‖inner ℂ x y - z‖ ≤ 1e-8*r*v + 1/10^140 := by
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans ha) (by norm_num)
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hb) (by norm_num)
  rw [← sub_add_sub_cancel (inner ℂ x y) (inner ℂ a b) z]
  refine (norm_add_le _ _).trans ((add_le_add (grid_pair x y a b eps h hy he) hz).trans ?_)
  rw [← add_assoc, ← add_mul, ← add_mul]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ (2e-12 + 9.99e-9) * (1.000000001*r) * (1.000000001*v) := by gcongr
    _ = ((2e-12 + 9.99e-9) * 1.000000001 * 1.000000001) * r * v := by ring
    _ ≤ 1e-8*r*v := by gcongr <;> norm_num

#print axioms grid_fee

end Karman.Wake
