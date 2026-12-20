import Karman.Harmonics
import Karman.Localization

/-! Apply the uniform low-harmonic comparison at the normalized crossing frequency. -/

namespace Karman.Wake
open MeasureTheory Filter

/-- The low harmonics use the normalized frequency band. From harmonic twelve
onward the two stream comparisons and the mass increment give separation. -/
theorem separated_harmonics {l : ℝ} {u : Jet ℝ} {z : ℂ}
    (hz : z.re = 0) (hf : |LC / l * z.im - 8.5561| < 0.00251)
    (index : ∀ k : ℕ, 2 ≤ k →
      (∀ v, Shifted l u (k * z) v 0 → v.u =ᵐ[dx] 0) → Resolvent l u (k * z))
    (low : ∀ nu : ℝ, |nu - 8.5561| < 0.00251 → ∀ k : ℕ, 2 ≤ k → k < 12 →
      ∀ v, Shifted l u (k * ((l / LC * nu : ℝ) : ℂ) * Complex.I) v 0 → v.u =ᵐ[dx] 0)
    (hl : 0 < l) (R : ℕ → Jet ℂ → ℝ) (m : Jet ℂ → ℝ)
    (hm : ∀ v, 0 ≤ m v)
    (hf' : ∀ k : ℕ, 12 ≤ k → ∀ v, Z v → R k v = R 12 v + (k-12 : ℝ) * m v)
    (hd : ∀ k : ℕ, 12 ≤ k → ∀ v, Shifted l u (k * z) v 0 → R k v = 0)
    (Ee Eo Be Bo Fe Fo : Jet ℂ → ℝ)
    (henergy : ∀ v, Z v → 0 ≤ Ee v ∧ 0 ≤ Eo v)
    (hzero : ∀ v, Z v → Ee v = 0 → Eo v = 0 → v.u =ᵐ[dx] 0)
    (hsplit : ∀ v, Z v → R 12 v = Be v + Bo v)
    (he : ∀ v, Z v → 0.449890 * Ee v ≤ Be v + Fe v)
    (ho : ∀ v, Z v → 0.449890 * Eo v ≤ Bo v + Fo v)
    (hge : ∀ v, Z v → Fe v ≤ 0.356898 * Ee v)
    (hgo : ∀ v, Z v → Fo v ≤ 0.356898 * Eo v) :
    ∀ k : ℕ, 2 ≤ k → Resolvent l u (k * z) := by
  have hc : 0 < LC := by
    rw [LC, Rat.cast_pos]
    decide +kernel
  have hscale : l / LC * (LC / l * z.im) = z.im := by
    rw [← mul_assoc, div_mul_div_cancel₀ hc.ne', div_self hl.ne', one_mul]
  have hlo := low _ hf
  rw [hscale] at hlo
  have eq : z = z.im * Complex.I := by apply Complex.ext <;> simp [hz]
  rw [eq] at hd index ⊢
  have hp := rotated_pos_twelve R Ee Eo Be Bo Fe Fo henergy hzero hsplit he ho hge hgo
  refine higher_resolvent R m hm hf' hp hd ?_ index
  intro k hk hlt v hv
  rw [← mul_assoc] at hv
  exact hlo k hk hlt v hv

#print axioms separated_harmonics

end Karman.Wake
