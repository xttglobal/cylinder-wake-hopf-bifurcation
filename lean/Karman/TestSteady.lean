import Karman.TestSol
import Karman.TestMomentum
import Karman.Statement

namespace Karman.Wake
open MeasureTheory Filter
open scoped Topology ContDiff

/-- The scalar test identities, wall trace and decay yield a steady flow. -/
theorem test_steady (q l : ℝ) (s : Flow)
    (data : X q s.vel ∧ D1 q s.pr ∧ Trace s.vel e₁ ∧
      Tendsto s.vel.u (comap radius atTop) (𝓝 0) ∧ ContinuousOn s.vel.u Ω ∧
      (∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x, partialD 0 φ x * s.vel.u x 0 ∂dx) + (∫ x, partialD 1 φ x * s.vel.u x 1 ∂dx) = 0) ∧
      (∀ (k : Idx) (φ : Point → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        -(∫ x, partialD 0 φ x * s.vel.d 0 x k ∂dx) - (∫ x, partialD 1 φ x * s.vel.d 1 x k ∂dx) +
        l * ((∫ x, φ x * s.vel.d 0 x k ∂dx) - (∫ x, φ x * conv s.vel.u s.vel x k ∂dx)) +
        (∫ x, partialD k φ x * s.pr.p x ∂dx) = 0)) : Steady q l s := by
  rcases data with ⟨hx, hp, htrace, hdecay, hc, hdiv, hmom⟩
  exact ⟨hx, hp, test_sol s.vel hx.1 hdiv, htrace, hdecay,
    test_momentum s q l hx.1 hp hc hmom⟩

#print axioms test_steady

end Karman.Wake
