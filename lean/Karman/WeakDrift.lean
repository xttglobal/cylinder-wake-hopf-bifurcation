import Karman.Localization
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Test the weak perturbation against its own image. Each mass factor
costs one inverse power of the square root of the mass weight. -/
theorem weak_drift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (Q : E →L[ℂ] E) {l r s : ℝ} (hl : 0 < l) (hr : 0 < r)
    (G M : E → ℝ) (hg : ∀ x, G x ≤ ‖x‖) (hm : ∀ x, M x ≤ ‖x‖ / r)
    (hg0 : ∀ x, 0 ≤ G x) (hm0 : ∀ x, 0 ≤ M x)
    (h : ∀ x y, ‖inner ℂ y (Q x)‖ ≤
      |l - LC| / l * G x * G y + LC * 66.5 * 0.0000002 * ‖x‖ * ‖y‖ +
      (0.32 * |l - LC| + LC * 0.000002) * M x * G y + |s| * M x * M y) :
    ‖Q‖ ≤ |l - LC| / l + LC * 66.5 * 0.0000002 +
      (0.32 * |l - LC| + LC * 0.000002 + |s| / r) / r := by
  have hc : 0 < LC := by
    rw [LC, Rat.cast_pos]
    decide +kernel
  apply Q.opNorm_le_bound (by positivity)
  intro x
  by_cases hx : Q x = 0
  · rw [hx, norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  have ht := h x (Q x)
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at ht
  refine ht.trans ?_
  calc
    _ ≤ |l - LC| / l * ‖x‖ * ‖Q x‖ + LC * 66.5 * 0.0000002 * ‖x‖ * ‖Q x‖ +
        (0.32 * |l - LC| + LC * 0.000002) * (‖x‖ / r) * ‖Q x‖ +
        |s| * (‖x‖ / r) * (‖Q x‖ / r) := by
      refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) ?_
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hg x) (by positivity))
          (hg _) (hg0 _) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hm x) (by positivity))
          (hg _) (hg0 _) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hm x) (abs_nonneg s))
          (hm _) (hm0 _) (by positivity)
    _ = _ := by ring

#print axioms weak_drift

end Karman.Wake
