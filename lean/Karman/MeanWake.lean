import Karman.MeanCube
import Karman.MeanFix

/-! # Mean wake estimate from the pointwise polar bounds -/

namespace Karman.Wake
open MeasureTheory Real Set

/-- Bound the omitted mean by cubing each profile with its polar area factor,
then comparing the resulting integrals on the wake and the reflected collar. -/
theorem mean_wake {l a b c d D : ℝ} (hl : 23.44 ≤ l)
    (f g h : ℝ → ℝ → ℝ) (t : ℝ → ℝ)
    (ha : a^3 ≤ ∫ r in Ioi (1599:ℝ), t r)
    (hb : b^3 ≤ ∫ r in Ioi (1599:ℝ), ∫ θ : ℝ, r * f r θ ^ 3)
    (hc : c^3 ≤ (∫ s in Ioi (0:ℝ), ∫ θ : ℝ, (1600+s) * g (1600+s) θ ^ 3) +
      (∫ r in Ioc (1599:ℝ) 1600, ∫ θ : ℝ, r * h r θ ^ 3))
    (ht : ∀ r ∈ Ioi (1599:ℝ), 0 ≤ t r ∧ t r ≤ 2*π/r^2)
    (hf : ∀ r ∈ Ioi (1599:ℝ), ∀ θ, 0 ≤ f r θ ∧ (π < |θ| → f r θ = 0) ∧
      f r θ ≤ 1 / (r * √(1 + 2 * polarY l r θ ^ 2)))
    (hg : ∀ r ∈ Ioi (1600:ℝ), ∀ θ, 0 ≤ g r θ ∧
      (¬ (|θ| ≤ π ∧ r * cos θ ≤ 1600) → g r θ = 0) ∧ g r θ ≤ exp (-((polarY l r θ) ^ 2)) / √r)
    (hh : ∀ r ∈ Ioc (1599:ℝ) 1600, ∀ θ, 0 ≤ h r θ ∧ (π < |θ| → h r θ = 0) ∧
      h r θ ≤ exp (-((polarY l (3200-r) θ) ^ 2)) / √(3200-r))
    (hd : d ≤ 0.00122 * √(0.59 * π / √2) * √(20 / (4 * 8.58)) +
      0.26 * 4.1e-8 * (2 * π * 1600) ^ ((1 : ℝ) / 3))
    (hD : D ≤ d + 0.26 * (0.230 * a + 3.42 * b + 1.94 * c)) : D < 0.06903 := by
  have hring := mean_ring hl (fun r θ => r * f r θ ^ 3) (fun r θ => r * g r θ ^ 3)
    (fun r θ => r * h r θ ^ 3) t a b c ha hb hc ht
    (fun r hr θ => mean_alg_cube hr (hf r hr θ).1 (hf r hr θ).2.1 (hf r hr θ).2.2)
    (fun r hr θ => mean_outer_cube hr (hg r hr θ).1 (hg r hr θ).2.1 (hg r hr θ).2.2)
    (fun r hr θ => mean_collar_cube hr (hh r hr θ).1 (hh r hr θ).2.1 (hh r hr θ).2.2)
  exact hD.trans_lt (omitted_with_collar hl hring.1 hring.2.1 hring.2.2 hd)

#print axioms mean_wake

end Karman.Wake
