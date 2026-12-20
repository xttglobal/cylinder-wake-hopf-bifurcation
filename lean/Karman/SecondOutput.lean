import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt

namespace Karman.Wake

/-- The change in the second harmonic output uses the curl bound for the
first mode against the trial and the tensor bound for both terms in the
second mode change. Here `n` measures the first mode fourth norm.
The second-mode constant `D` applies to the test, with a derivative on `y`. -/
theorem second_output {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] F) (P Z x y : E) (n : E → ℝ) (p z C D a b : ℝ)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hn : ∀ v, 0 ≤ n v) (hp : n P ≤ p) (hz : n Z ≤ z)
    (hx : ‖x‖ ≤ a) (hx' : n x ≤ C*a) (hy : ‖y‖ ≤ b)
    (h₁ : ∀ v w, ‖B v w‖ ≤ (C+D)*n w*‖v‖)
    (h₂ : ∀ v w, ‖B v w‖ ≤ Real.sqrt 2*n v*(D*‖w‖)) :
    ‖B (P+x) (Z+y) - B P Z‖ ≤ (C+D)*z*a + Real.sqrt 2*(p+C*a)*D*b := by
  have hZ : ‖B x Z‖ ≤ (C+D)*z*a :=
    (h₁ x Z).trans (mul_le_mul (mul_le_mul_of_nonneg_left hz (add_nonneg hc hd))
      hx (norm_nonneg _) (mul_nonneg (add_nonneg hc hd) ((hn Z).trans hz)))
  have hY : ‖B P y + B x y‖ ≤ Real.sqrt 2*(p+C*a)*D*b := by
    refine (norm_add_le _ _).trans ((add_le_add (h₂ P y) (h₂ x y)).trans ?_)
    rw [← add_mul, ← mul_add, mul_assoc _ D b]
    have hpx := add_le_add hp hx'
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpx (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hy hd) (mul_nonneg hd (norm_nonneg y))
      (mul_nonneg (Real.sqrt_nonneg _) ((add_nonneg (hn P) (hn x)).trans hpx))
  rw [map_add (B (P+x)), map_add B, LinearMap.add_apply _ _ Z, LinearMap.add_apply _ _ y,
    add_assoc, add_sub_cancel_left]
  exact (norm_add_le _ _).trans (add_le_add hZ hY)

#print axioms second_output

end Karman.Wake

