import Karman.LowTarget
import Karman.RotationJoin
import Karman.DriftMass
import Karman.GramFlux

namespace Karman.Wake

variable {E F G : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The stress estimate with binary64 weights gives the low-mode bound
at any admissible target `σ`. -/
theorem low_stress
    (L A : E →L[ℂ] E) (Λ : E →L[ℂ] F) (P : E →L[ℂ] G)
    (g m : E → ℝ) (d : ℂ) {l r s : ℝ} {k : ℕ} (hl : l ∈ J) (hk : 2 ≤ k)
    (hr : 0.1868 * k ≤ r) (hs : |s| ≤ 0.002511 * k)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (hg : ∀ v, g v ≤ ‖v‖) (hm : ∀ v, m v ≤ ‖v‖ / r)
    (hg0 : ∀ v, 0 ≤ g v) (hm0 : ∀ v, 0 ≤ m v) (hd : d ≠ 0) (hb : ‖d‖ ≤ 1.0018)
    (hc : ∀ w, 0.29969 * ‖w‖^2 ≤ (d * inner ℂ w (L w)).re + ‖Λ w‖^2)
    (hΔ : ∀ x y, ‖inner ℂ y ((L - A) x)‖ ≤
      |l - LC| / l * g x * g y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
      (0.32 * |l - LC| + LC * 0.000002) * m x * g y + |s| * m x * m y)
    (b σ : ℝ) (hσ : 0.0733 ≤ σ)
    (htop : b < (0.29969 - 1.0018 * σ) /
      (1 + ((σ + 0.00138) / (3602879701896397 / 18014398509481984))^2 +
        (0.0215 / (5404319552844595 / 36028797018963968))^2))
    (hG : ∀ x, ∃ v t, (∀ w, inner ℂ x (Λ w) - inner ℂ (A v) w = inner ℂ t (P w)) ∧
      ‖t‖^2 + ((3602879701896397 / 18014398509481984 : ℝ) * ‖v‖)^2 +
        ((5404319552844595 / 36028797018963968 : ℝ) * m v)^2 ≤ b * ‖x‖^2) :
    ∀ v, 0.0733 * ‖v‖ ≤ ‖L v‖ := by
  refine low_target L A Λ m hm0 ?_ (rotation_norm L Λ hb hc)
    (drift_mass (L - A) hl hk hr hs g m hg hm hg0 hm0 hΔ) b σ hσ htop ?_
  · simpa only [add_zero] using (rotation_index L Λ hd (by norm_num) hc).2 0 isCompactOperator_zero
  intro x
  obtain ⟨v, t, he, ht⟩ := hG x
  -- Cancel the common penalties in gram_flux to isolate the residual estimate.
  have hres := le_of_add_le_add_right (le_of_add_le_add_right
    (gram_flux Λ A P hP x v t (m v) _ he le_rfl))
  exact ⟨v, (add_le_add (add_le_add hres le_rfl) le_rfl).trans ht⟩

#print axioms low_stress

end Karman.Wake
