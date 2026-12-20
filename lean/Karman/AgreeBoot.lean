import Karman.AgreeTail
import Karman.AgreeRows

/-! # Agreement after two gains of integrability on the annulus -/

namespace Karman.Wake

open MeasureTheory Filter

/-- The annular error starts in the data space `E`. Two applications of the
restricted equation place it first in the class `L` and then in the image
of the bounded rows `D`, where the contraction forces it to vanish. -/
theorem agree_boot {E X D : Type} [AddCommGroup E] [AddCommGroup X] [NormedAddCommGroup D]
    (K Ki Ko : E →+ X) (r : X →+ E) (P : X → Field ℝ)
    (u v c y₀ y₁ observed R f₀ f₁ n₀ n₁ b₁ : X)
    (hsplit : ∀ x, Ki x + Ko x = K x)
    (hv : v = c + y₀ + y₁)
    (hrep : c = observed - K (r c) - Ki (r y₁))
    (hy₀ : y₀ = -(f₀ + n₀ + K (r y₀)))
    (hy₁ : y₁ = -(f₁ + b₁ + n₁ + Ko (r y₁)))
    (hR : R = observed - (f₀ + f₁))
    (hup : u = R - (K (r u) + b₁ + (n₀ + n₁)))
    (j : D →+ E) (hj : Function.Injective j) (L : E → Prop)
    (h8 : ∀ x, L (-r (K x))) (hb : ∀ x, L x → ∃ d, j d = -r (K x))
    (hq : ∀ d, ∃ d', j d' = -r (K (j d)) ∧ ‖d'‖ ≤ 0.770000001 * ‖d‖)
    {l M : ℝ} {z : Jet ℝ}
    (hz : ∀ᵐ y ∂dx, 1600 < radius y → correction l z y = P v y)
    (hu : ∀ᵐ y ∂dx, 1600 < radius y → Real.sqrt (sq (P u y)) ≤ 0.35 * M) :
    ∀ᵐ y ∂dx, 1600 < radius y → Real.sqrt (sq (correction l z y)) ≤ 0.35 * M := by
  have he := agree_incident K Ki Ko r u v c y₀ y₁ observed R f₀ f₁ n₀ n₁ b₁
    hsplit hv hrep hy₀ hy₁ hR hup
  have hfix : r (v - u) = -r (K (r (v - u))) := (congrArg r he).trans (map_neg r _)
  have hL := h8 (r (v - u))
  rw [← hfix] at hL
  obtain ⟨d, hd⟩ := hb _ hL
  have hjd := hd.trans hfix.symm
  obtain ⟨d', hd', hn⟩ := hq d
  have hsame : d' = d := by
    apply hj
    rw [hd', hjd, ← hfix]
  rw [hsame] at hn
  have hd0 : d = 0 := by
    apply norm_eq_zero.mp
    linarith only [hn, norm_nonneg d]
  have hvu : v = u := by
    apply sub_eq_zero.mp
    rw [he, ← hjd, hd0, map_zero, map_zero, neg_zero]
  filter_upwards [hz, hu] with y hzy huy
  intro hy
  rw [hzy hy, hvu]
  exact huy hy

#print axioms agree_boot

end Karman.Wake
