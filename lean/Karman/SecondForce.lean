import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Change in the second harmonic forcing when the first mode changes by
`x`. The fourth norm `n` controls each of the two mixed terms separately. -/
theorem second_force {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] F) (P x : E) (n : E → ℝ) (W p C a : ℝ)
    (hw : 0 ≤ W) (hn : ∀ v, 0 ≤ n v) (hp : n P ≤ p) (hx : n x ≤ C*a)
    (h : ∀ v w, ‖B v w‖ ≤ W/Real.sqrt 2 * n v * n w) :
    ‖B (P+x) (P+x) - B P P‖ ≤ W*Real.sqrt 2*(p+C*a/2)*C*a := by
  have hW := div_nonneg hw (Real.sqrt_nonneg 2)
  have bound {v w : E} {u t : ℝ} (hv : n v ≤ u) (ht : n w ≤ t) :
      ‖B v w‖ ≤ W / Real.sqrt 2 * u * t :=
    (h v w).trans (mul_le_mul (mul_le_mul_of_nonneg_left hv hW) ht (hn w)
      (mul_nonneg hW ((hn v).trans hv)))
  have coeff : W / Real.sqrt 2 = W * Real.sqrt 2 / 2 := by
    rw [div_eq_iff (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)).ne',
      div_mul_eq_mul_div, mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
    ring
  rw [map_add B, LinearMap.add_apply, map_add, map_add, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ((add_le_add (bound hp hx)
    ((norm_add_le _ _).trans (add_le_add (bound hx hp) (bound hx hx)))).trans_eq ?_)
  rw [coeff]
  ring

#print axioms second_force

end Karman.Wake
