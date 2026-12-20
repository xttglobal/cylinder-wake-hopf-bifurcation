import Karman.Harmonics
import Karman.MassStep

/-! Higher harmonic exclusion with the comparison from `oscillation/tools/inverse.py`. -/

namespace Karman.Wake
open MeasureTheory Filter

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The test in `Karman/GramFlux.lean` with a variable squared norm bound. -/
private theorem gram_high_bound (Λ : E →L[ℂ] F) (P : E →L[ℂ] G) (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    {top : ℝ} (htop : 0 ≤ top)
    (hG : ∀ x, ∃ g, (∀ w, inner ℂ x (Λ w) = inner ℂ g (P w)) ∧
      ‖g‖^2 ≤ top * ‖x‖^2) (w : E) : ‖Λ w‖^2 ≤ top * ‖w‖^2 := by
  by_cases hw : Λ w = 0
  · rw [hw, norm_zero, zero_pow (by decide)]
    exact mul_nonneg htop (sq_nonneg _)
  obtain ⟨g, he, hg⟩ := hG (Λ w)
  have ht : ‖Λ w‖^2 ≤ ‖g‖ * ‖w‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, he w]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hP w) (norm_nonneg g))
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hw) 2)
  calc
    ‖Λ w‖^2 * ‖Λ w‖^2 = (‖Λ w‖^2)^2 := (pow_two _).symm
    _ ≤ (‖g‖ * ‖w‖)^2 := pow_le_pow_left₀ (sq_nonneg _) ht 2
    _ = ‖g‖^2 * ‖w‖^2 := mul_pow _ _ _
    _ ≤ top * ‖Λ w‖^2 * ‖w‖^2 := mul_le_mul_of_nonneg_right hg (sq_nonneg _)
    _ = top * ‖w‖^2 * ‖Λ w‖^2 := mul_right_comm _ _ _

/-- Deduct the remainder and the Gram bound from the exact comparison at twelve.
The nonnegative mass increment then propagates positivity to all higher modes. -/
theorem high_gap {l : ℝ} {u : Jet ℝ} {z : ℂ} (hl : 0 < l) (hz : z.re = 0) (hi : 0 < z.im)
    (index : ∀ k : ℕ, 2 ≤ k →
      (∀ v, Shifted l u (k * z) v 0 → v.u =ᵐ[dx] 0) → Resolvent l u (k * z))
    (low : ∀ k : ℕ, 2 ≤ k → k < 12 → ∀ v, Shifted l u (k * z) v 0 → v.u =ᵐ[dx] 0)
    (δ γ top : ℝ) (V : Jet ℂ → E) (Λ : E →L[ℂ] F) (P : E →L[ℂ] G)
    (hd : 0 ≤ δ) (hV : ∀ v, Z v → V v = 0 → v.u =ᵐ[dx] 0)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (htop : 0 ≤ top)
    (hc₀ : (8106479329266893/18014398509481984:ℝ) - γ - 1.014*(LC*0.0000002*31) - top >
      1.014*0.091)
    (hc : ∀ v, Z v → ∃ r : ℝ, r ≤ 1.014*(LC*0.0000002*31)*‖V v‖^2 ∧
      ((8106479329266893/18014398509481984:ℝ) - γ)*‖V v‖^2 ≤
        highForm l u z δ 12 v + ‖Λ (V v)‖^2 + r)
    (hG : ∀ x, ∃ g, (∀ w, inner ℂ x (Λ w) = inner ℂ g (P w)) ∧
      ‖g‖^2 ≤ top * ‖x‖^2) :
    ∀ k : ℕ, 2 ≤ k → Resolvent l u (k * z) := by
  obtain ⟨m, hm, hform, hdiag⟩ := mass_step (u := u) hl hz hi hd
  have hpos : ∀ v, Z v → ¬ v.u =ᵐ[dx] 0 → 0 < highForm l u z δ 12 v := by
    intro v hv hn
    have hne : V v ≠ 0 := fun h => hn (hV v hv h)
    obtain ⟨r, hr, hcomp⟩ := hc v hv
    have hgap := mul_pos (lt_trans (by norm_num : (0 : ℝ) < 1.014*0.091) hc₀)
      (pow_pos (norm_pos_iff.mpr hne) 2)
    rw [sub_mul, sub_mul] at hgap
    linarith only [hgap, hcomp, hr, gram_high_bound Λ P hP htop hG (V v)]
  have hzi : (z.im : ℂ) * Complex.I = z := by
    simpa only [hz, Complex.ofReal_zero, zero_add] using Complex.re_add_im z
  have h := higher_resolvent (l := l) (u := u) (w := z.im) (highForm l u z δ) m hm hform hpos
  simp only [hzi] at h
  exact h hdiag low index

#print axioms high_gap

end Karman.Wake
