import Karman.MeanRotate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

namespace Karman.Wake

/-- Apply a mean output bound at the given radius and express the rotated
operator bound in millionths with the margin used for the mean correction. -/
theorem mean_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E →L[ℝ] ℂ) (x : E) (p r : ℝ) (hp : 0 ≤ p)
    (h : ∀ u, ‖R u‖ ≤ p * ‖u‖) (hx : ‖x‖ ≤ r) :
    ‖R x‖ ≤ p * r ∧ ∃ S : E →L[ℝ] ℂ, (∀ u, S u = rotate (R u)) ∧
      ‖S‖ ≤ 1000000 * 1.006057 * p := by
  refine ⟨(h x).trans (mul_le_mul_of_nonneg_left hx hp), rotate 1 • R, ?_, ?_⟩
  · intro u
    change rotate 1 * R u = rotate (R u)
    simp only [rotate, mul_one, mul_assoc]
  · refine (norm_smul_le (rotate 1) R).trans ?_
    rw [rotate_norm, norm_one, mul_one]
    exact mul_le_mul (by norm_num) (R.opNorm_le_bound hp h) (norm_nonneg R) (by norm_num)

#print axioms mean_apply

end Karman.Wake
