import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Rescaling the second coordinate in the trial divides its dual coefficient
by the same weight. The coefficients and trial coordinates may have either sign. -/
private theorem weighted_pair {a t u v : ℝ} (p q : ℝ) (ht : t ≠ 0) (ha : 0 ≤ a)
    (h : u ^ 2 + (t * v) ^ 2 ≤ a ^ 2) :
    p * u + q * v ≤ a * Real.sqrt (p ^ 2 + (q / t) ^ 2) := by
  have hn := add_nonneg (sq_nonneg p) (sq_nonneg (q / t))
  refine le_of_sq_le_sq ?_ (mul_nonneg ha (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hn, mul_comm (a ^ 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hn)
  rw [add_comm (u ^ 2), sq_add_sq_mul_sq_add_sq, ← mul_assoc (q / t) t v,
    div_mul_cancel₀ q ht]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Combine the mass and curl features of both trials in the linear overlap bound. -/
theorem second_linear {a b W pd ld hz kz hp u v r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 ≤ W) (hu : u ^ 2 + (0.186 * v) ^ 2 ≤ a ^ 2)
    (hr : r ^ 2 + (0.186 * s) ^ 2 ≤ a ^ 2) :
    W * (pd * u + ld * v) + (hz * r + kz * s) + Real.sqrt 2 * hp * b ≤
      W * a * Real.sqrt (pd ^ 2 + (ld / 0.186) ^ 2) + Real.sqrt 2 * hp * b +
      a * Real.sqrt (hz ^ 2 + (kz / 0.186) ^ 2) := by
  clear hb
  have ht : (0.186 : ℝ) ≠ 0 := by norm_num
  rw [add_right_comm (W * (pd * u + ld * v)), mul_assoc W a]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (weighted_pair pd ld ht ha hu) hw) le_rfl) (weighted_pair hz kz ht ha hr)

#print axioms weighted_pair
#print axioms second_linear

end Karman.Wake
