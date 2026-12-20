import Karman.Statement
import Mathlib.Tactic.Linarith

namespace Karman.Wake
open MeasureTheory

/-- Testing at opposite inputs isolates the linear operator at every parameter.
The frequency and quadratic terms then follow by choosing their coefficients. -/
theorem test_commute {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ℝ → Field ℝ → F →ₗ[ℝ] ℝ)
    (R : ℝ → X →L[ℝ] X) (U : ℝ → F →L[ℝ] F) (w : ℝ)
    (T : ℝ → X →L[ℝ] F) (B : X →L[ℝ] F) (N : X →L[ℝ] X →L[ℝ] F)
    (hs : ∀ v, (∀ᵐ t ∂dτ, ∀ φ, Test φ → P t φ v = 0) → v = 0)
    (hp : ∀ θ p y, ∀ᵐ t ∂dτ, ∀ φ, Test φ → ∀ ω : ℝ,
      P t φ (U θ (T p y)) + (ω-w)*P t φ (U θ (B y)) + p*P t φ (U θ (N y y)) =
      P t φ (T p (R θ y)) + (ω-w)*P t φ (B (R θ y)) + p*P t φ (N (R θ y) (R θ y))) :
    (∀ θ p y, U θ (T p y) = T p (R θ y)) ∧ (∀ θ y, U θ (B y) = B (R θ y)) ∧
    (∀ θ y, U θ (N y y) = N (R θ y) (R θ y)) := by
  have hT : ∀ θ p y, U θ (T p y) = T p (R θ y) := by
    intro θ p y
    apply sub_eq_zero.mp
    apply hs
    filter_upwards [hp θ p y, hp θ p (-y)] with t ht ht'
    intro φ hφ
    have h₁ := ht φ hφ w
    have h₂ := ht' φ hφ w
    simp only [sub_self, zero_mul, add_zero, map_neg, neg_apply, neg_neg] at h₁ h₂
    rw [map_sub]
    linarith only [h₁, h₂]
  refine ⟨hT, ?_, ?_⟩
  · intro θ y
    apply sub_eq_zero.mp
    apply hs
    filter_upwards [hp θ 0 y] with t ht
    intro φ hφ
    rw [map_sub, sub_eq_zero]
    simpa only [hT, add_sub_cancel_left, one_mul, zero_mul, add_zero, add_right_inj]
      using ht φ hφ (w + 1)
  · intro θ y
    apply sub_eq_zero.mp
    apply hs
    filter_upwards [hp θ 1 y] with t ht
    intro φ hφ
    rw [map_sub, sub_eq_zero]
    simpa only [hT, sub_self, zero_mul, add_zero, one_mul, add_right_inj] using ht φ hφ w

#print axioms test_commute

end Karman.Wake
