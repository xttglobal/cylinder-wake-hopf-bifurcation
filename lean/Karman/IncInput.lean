import Karman.IncInterpolate
import Karman.IncRoot
import Karman.IncSource

namespace Karman.Wake

open MeasureTheory

namespace Incident

/-! Increment and incident source bounds from the tight case of `incscalar.py`. -/

noncomputable def incD : ℝ := 0.00003467 / 0.186

noncomputable def incD4 : ℝ :=
  0.00003467 * incRoot (incRoot (1 / (12.56 * 0.186^2)))

noncomputable def incS1 (p : ℝ) : ℝ :=
  23.49 * incRoot 2 / 2 * (p * 0.000071 + 1.32e-8 / 2)

noncomputable def incS2 (q : ℝ) : ℝ :=
  23.49 * incRoot 2 / 2 * (q * incD4 + incD4 * incD4 / 2)

end Incident

open Incident

/-- Combine the fourth moment estimate and interpolation to bound both incident sources. -/
theorem inc_input {α : Type} [MeasurableSpace α] (μ : Measure α)
    (A B C E : α → ℝ) (f z w : ℝ)
    (ha : ∀ᵐ t ∂μ, 0 ≤ A t) (hb : ∀ᵐ t ∂μ, 0 ≤ B t)
    (hc : ∀ᵐ t ∂μ, 0 ≤ C t) (he : ∀ᵐ t ∂μ, 0 ≤ E t)
    (ht : ∀ᵐ t ∂μ, C t ^ 5 = A t ^ 4 * B t)
    (ht' : ∀ᵐ t ∂μ, E t ^ 2 = A t * B t)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (l p q s r J : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 23.49)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z) (hw : 0 ≤ w) (hf : 0 ≤ f)
    (hs : s ≤ l/Real.sqrt 2 * (p*z+w/2)) (hr : r ≤ l/Real.sqrt 2 * (q*f+f^2/2))
    (hJ : 0 ≤ J) (hY : f^2 ≤ 1 / (2*Real.pi) * J^2)
    (hH : J^4 ≤ 0.00003467^4 * (Real.pi / 0.186^2))
    (hd' : (∫ t, A t ∂μ) ≤ incD^2) (hf' : (∫ t, B t ∂μ) ≤ f^4)
    (hz' : z^6 = (∫ t, E t ∂μ)^2) (hw' : w^6 = (∫ t, C t ∂μ)^5)
    (h₁ : incD*incD4^2 ≤ 0.000071^3) (h₂ : incD^4*incD4^2 ≤ (1.32e-8)^3) :
    s ≤ incS1 p ∧ r ≤ incS2 q := by
  have hf₄ : f ≤ incD4 := inc_root_fourth (K := 0.186) (V := 0.00003467)
    (by positivity) (by positivity) hJ hY hH
  obtain ⟨hz₃, hw₁₂⟩ := inc_interpolate μ A B C E incD incD4 z w ha hb hc he ht ht' hA hB
    (by unfold incD; positivity) (hf.trans hf₄) hd' (hf'.trans (pow_le_pow_left₀ hf hf₄ 4))
    hz' hw' h₁ h₂
  exact inc_source l s r (incRoot 2) p q z w f incD4 hl hl' hp hq hz hf hs hr hw hz₃ hw₁₂
    hf₄ (sqrt_incRoot 2)

#print axioms inc_input

end Karman.Wake
