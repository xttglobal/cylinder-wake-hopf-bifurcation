import Karman.OscShift

namespace Karman.Wake
open MeasureTheory

/-- Rotating each coefficient gives the tested expression at the rotated input. -/
theorem test_rotate {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ℝ → Field ℝ → F →ₗ[ℝ] ℝ)
    (R : ℝ → X →L[ℝ] X) (U : ℝ → F →L[ℝ] F) (w : ℝ)
    (T : ℝ → X →L[ℝ] F) (B : X →L[ℝ] F) (N : X →L[ℝ] X →L[ℝ] F)
    (hp : Function.Periodic P (2 * Real.pi))
    (hu : ∀ θ y, ∀ᵐ t ∂dτ, ∀ φ, Test φ → P t φ (U θ y) = P (t + θ) φ y)
    (θ p : ℝ) (y : X) (f : ℝ → Field ℝ → ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi))
    (h₁ : ∀ᵐ t ∂dτ, ∀ φ, Test φ → ∀ ω : ℝ,
      f t φ ω = P t φ (T p y) + (ω - w) * P t φ (B y) + p * P t φ (N y y))
    (h₂ : ∀ᵐ t ∂dτ, ∀ φ, Test φ → ∀ ω : ℝ,
      f (t + θ) φ ω = P t φ (T p (R θ y)) + (ω - w) * P t φ (B (R θ y)) +
        p * P t φ (N (R θ y) (R θ y))) :
    ∀ᵐ t ∂dτ, ∀ φ, Test φ → ∀ ω : ℝ,
      P t φ (U θ (T p y)) + (ω - w) * P t φ (U θ (B y)) + p * P t φ (U θ (N y y)) =
      P t φ (T p (R θ y)) + (ω - w) * P t φ (B (R θ y)) + p * P t φ (N (R θ y) (R θ y)) := by
  have hper : Function.Periodic (fun t => ∀ φ, Test φ → ∀ ω : ℝ,
      f t φ ω = P t φ (T p y) + (ω - w) * P t φ (B y) + p * P t φ (N y y))
      (2 * Real.pi) := by
    intro t
    dsimp only
    rw [hf t, hp t]
  filter_upwards [osc_shift _ hper h₁ θ, h₂, hu θ (T p y), hu θ (B y), hu θ (N y y)]
    with t hshift hrot hT hB hN
  intro φ hφ ω
  rw [hT φ hφ, hB φ hφ, hN φ hφ, ← hshift φ hφ ω, hrot φ hφ ω]

#print axioms test_rotate

end Karman.Wake
