import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Transfer the relative grid error for squared norms to two norm bounds,
including the rounding allowance in the reported radius. -/
theorem grid_scalar_norm {x a r q : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hq : q ≤ 2e-12)
    (he : |x ^ 2 - a ^ 2| ≤ q * a ^ 2) (hu : a ≤ 1.000000001 * r) :
    x ≤ 1.00000001 * r ∧ a ≤ 1.00000000001 * x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg a)))
  have hc : (0 : ℝ) ≤ 1.00000000001 := by norm_num
  constructor
  · have hxa : x ≤ 1.00000000001 * a := by
      apply (sq_le_sq₀ hx (mul_nonneg hc ha)).mp
      rw [mul_pow]
      linarith only [hhi, sq_nonneg a]
    linarith only [hxa, hu, ha]
  · apply (sq_le_sq₀ ha (mul_nonneg hc hx)).mp
    rw [mul_pow]
    linarith only [hlo, sq_nonneg a]

#print axioms grid_scalar_norm

end Karman.Wake
