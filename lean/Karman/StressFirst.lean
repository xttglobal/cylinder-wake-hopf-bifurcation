import Karman.RotationJoin
import Karman.FirstDrift
import Karman.GramFlux

namespace Karman.Wake

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The weak drift estimate and the stress certificate exclude a second
small direction in the first harmonic and give the compact perturbation test. -/
theorem stress_first
    (L A : E →L[ℂ] E) (Λ : E →L[ℂ] F) (f : F →L[ℂ] ℂ) (P : E →L[ℂ] G)
    (g m : E → ℝ) (d : ℂ)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (hg : ∀ v, g v ≤ ‖v‖) (hm : ∀ v, m v ≤ ‖v‖ / 0.186)
    (hg0 : ∀ v, 0 ≤ g v) (hm0 : ∀ v, 0 ≤ m v) (hd : d ≠ 0) (hb : ‖d‖ ≤ 1.00006)
    (hc : ∀ w, 0.2989 * ‖w‖^2 ≤ (d * inner ℂ w (L w)).re + ‖Λ w‖^2)
    (hΔ : ∀ x y, ‖inner ℂ y ((L - A) x)‖ ≤
      0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
      (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y)
    (hG : ∀ x, f x = 0 → ∃ v t, (∀ w, inner ℂ x (Λ w) - inner ℂ (A v) w = inner ℂ t (P w)) ∧
          ‖t‖^2 + (0.2 * ‖v‖)^2 + (0.15 * m v)^2 ≤ 0.160591 * ‖x‖^2) :
    (∀ x y : E, (∀ p q : ℂ, ‖L (p • x + q • y)‖ ≤ 0.090 * ‖p • x + q • y‖) →
      ¬ LinearIndependent ℂ ![x, y]) ∧
    (∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L + K) → Function.Surjective (L + K)) := by
  refine rotation_first L A Λ f m hm0 d hd hb hc
    (first_drift (L - A) g m hg hm hg0 hm0 hΔ) ?_
  intro x hx
  obtain ⟨v, t, he, ht⟩ := hG x hx
  exact ⟨v, gram_flux Λ A P hP x v t (m v) _ he ht⟩

#print axioms stress_first

end Karman.Wake
