import Karman.AgreeRows
import Karman.Statement

/-! # Transfer of the exterior row bound to the wake correction -/

namespace Karman.Wake

open MeasureTheory Filter

/-- Agreement of the two exterior representatives transfers the bound on
the row solution to the correction almost everywhere beyond radius 1600. -/
theorem agree_tail {E : Type} [NormedAddCommGroup E]
    (K Ki Ko : E →+ Field ℝ) (r : Field ℝ →+ E)
    (u v c y₀ y₁ observed R f₀ f₁ n₀ n₁ b₁ : Field ℝ)
    (hsplit : ∀ x, Ki x + Ko x = K x)
    (hv : v = c + y₀ + y₁)
    (hrep : c = observed - K (r c) - Ki (r y₁))
    (hy₀ : y₀ = -(f₀ + n₀ + K (r y₀)))
    (hy₁ : y₁ = -(f₁ + b₁ + n₁ + Ko (r y₁)))
    (hR : R = observed - (f₀ + f₁))
    (hup : u = R - (K (r u) + b₁ + (n₀ + n₁)))
    (hb : ∀ x, ‖r (K x)‖ ≤ 0.770000001 * ‖x‖)
    {l M : ℝ} {z : Jet ℝ}
    (hz : ∀ᵐ y ∂dx, 1600 < radius y → correction l z y = v y)
    (hu : ∀ᵐ y ∂dx, 1600 < radius y → Real.sqrt (sq (u y)) ≤ 0.35 * M) :
    ∀ᵐ y ∂dx, 1600 < radius y → Real.sqrt (sq (correction l z y)) ≤ 0.35 * M := by
  have he := agree_incident K Ki Ko r u v c y₀ y₁ observed R f₀ f₁ n₀ n₁ b₁
    hsplit hv hrep hy₀ hy₁ hR hup
  have hvu := agree_rows (fun x => r (K x)) K r v u he
    (fun x => map_neg r (K x)) (map_zero K) hb
  filter_upwards [hz, hu] with y hzy huy
  intro hy
  rw [hzy hy, hvu]
  exact huy hy

#print axioms agree_tail

end Karman.Wake
