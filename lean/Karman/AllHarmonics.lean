import Karman.Harmonics
import Karman.MassStep
import Karman.GramFlux

/-! Exclusion of all higher harmonics by the low kernel tests and the Gram bound. -/

namespace Karman.Wake
open MeasureTheory Filter

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The Gram estimate leaves a strictly positive gap at harmonic twelve.
The nonnegative mass increment then excludes kernels at every higher harmonic. -/
theorem all_harmonics {l : ℝ} {u : Jet ℝ} {z : ℂ} (hl : 0 < l) (hz : z.re = 0) (hi : 0 < z.im)
    (index : ∀ k : ℕ, 2 ≤ k →
      (∀ v, Shifted l u (k * z) v 0 → v.u =ᵐ[dx] 0) → Resolvent l u (k * z))
    (low : ∀ k : ℕ, 2 ≤ k → k < 12 → ∀ v, Shifted l u (k * z) v 0 → v.u =ᵐ[dx] 0)
    (δ : ℝ) (V : Jet ℂ → E) (Λ : E →L[ℂ] F) (P : E →L[ℂ] G)
    (hd : 0 ≤ δ) (hV : ∀ v, Z v → V v = 0 → v.u =ᵐ[dx] 0)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    (hc : ∀ v, Z v → 0.449890 * ‖V v‖^2 ≤ highForm l u z δ 12 v + ‖Λ (V v)‖^2)
    (hG : ∀ x, ∃ g, (∀ w, inner ℂ x (Λ w) = inner ℂ g (P w)) ∧
      ‖g‖^2 ≤ 0.356898 * ‖x‖^2) :
    ∀ k : ℕ, 2 ≤ k → Resolvent l u (k * z) := by
  obtain ⟨m, hm, hform, hdiag⟩ := mass_step (u := u) hl hz hi hd
  have hpos : ∀ v, Z v → ¬ v.u =ᵐ[dx] 0 → 0 < highForm l u z δ 12 v := by
    intro v hv hn
    have hne : V v ≠ 0 := fun h => hn (hV v hv h)
    linarith only [hc v hv, gram_high Λ P hP hG (V v), pow_pos (norm_pos_iff.mpr hne) 2]
  have hzi : (z.im : ℂ) * Complex.I = z := by
    simpa only [hz, Complex.ofReal_zero, zero_add] using Complex.re_add_im z
  have h := higher_resolvent (l := l) (u := u) (w := z.im) (highForm l u z δ) m hm hform hpos
  simp only [hzi] at h
  exact h hdiag low index

#print axioms all_harmonics

end Karman.Wake
