import Karman.MeanPressure

namespace Karman.Wake
open MeasureTheory Filter

theorem mean_index {X F U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup U] [Module ℝ U]
    (T : X →L[ℝ] F) (A : X →ₗ[ℝ] U) (q l : ℝ) (u : Jet ℝ)
    (rep : X → Jet ℝ) (Pm : F →ₗ[ℝ] Field ℝ)
    (h₁ : H1 q l u) (hx : ∀ x, X₀ q (rep x))
    (hpr : ∀ x, ∃ p : Pressure ℝ, D1 q p ∧ ∀ᵐ y ∂dx, ∀ i,
      Pm (T x) y i = -lin l u (rep x) y i + p.grad y i)
    (hinj : ∀ x, A x = 0 → (rep x).u =ᵐ[dx] 0 → x = 0) :
    ∀ x, T x = 0 → A x = 0 → x = 0 := by
  intro x hT hA
  obtain ⟨p, hp, he⟩ := mean_pressure T q l u rep Pm hpr x hT
  exact hinj x hA (h₁ (rep x) (hx x) p hp he)

#print axioms mean_index

end Karman.Wake
