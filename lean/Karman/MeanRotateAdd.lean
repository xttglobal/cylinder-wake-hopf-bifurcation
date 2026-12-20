import Karman.MeanRotate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Rotation of mean contributions and response operators

The common phase and unit conversion distribute over the three mean terms.
A pointwise estimate in the rotated coordinates controls the operator norm
of the rotated response.
-/

namespace Karman.Wake

theorem mean_rotate_add (x a b c : ℂ) (h : x = a + b + c) :
    rotate x = rotate a + rotate b + rotate c := by
  simp only [h, rotate, mul_add]

theorem mean_rotated_op {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E →L[ℝ] ℂ) (p : ℝ) (hp : 0 ≤ p)
    (h : ∀ u, ‖rotate (R u)‖ ≤ p*‖u‖) :
    ∃ S : E →L[ℝ] ℂ, (∀ u, S u = rotate (R u)) ∧ ‖S‖ ≤ p := by
  let S : E →L[ℝ] ℂ := rotate 1 • R
  have hS : ∀ u, S u = rotate (R u) := by
    intro u
    simp only [S, ContinuousLinearMap.smul_apply, smul_eq_mul, rotate, mul_one, mul_assoc]
  refine ⟨S, hS, S.opNorm_le_bound hp ?_⟩
  intro u
  rw [hS]
  exact h u

#print axioms mean_rotate_add
#print axioms mean_rotated_op

end Karman.Wake
