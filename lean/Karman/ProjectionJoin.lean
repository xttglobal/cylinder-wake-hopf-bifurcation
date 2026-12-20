import Karman.EvenSeries
import Karman.ProjectedFirst
import Karman.ProjectedLimit
import Karman.SignedProjection

/-! The projected residual along an even analytic parameter branch. -/

open Filter
open scoped Topology

namespace Karman.Wake

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The branch derivative solves the forced first variation. The projected
coefficient is common to all solutions, so no choice of kernel component is needed. -/
theorem projection_join (N : E →L[ℝ] E →L[ℝ] F) (φ : F →L[ℝ] ℂ)
    (T : ℝ → E →L[ℝ] F) (B : E →L[ℝ] F) (L W : ℝ → ℝ) (P : ℝ → E)
    (l w : ℝ) (m : ℂ)
    (hL : L 0 = l) (hW : W 0 = w) (al : AnalyticAt ℝ L 0) (aw : AnalyticAt ℝ W 0)
    (ev : ∀ᶠ x in 𝓝 (0 : ℝ), L (-x) = L x ∧ W (-x) = W x)
    (hp : DifferentiableAt ℝ P 0) (hT : DifferentiableAt ℝ T l)
    (hφ : ∀ y, φ (T l y) = 0) (hm : φ (deriv T l (P 0)) = -m)
    (hb : φ (B (P 0)) = Complex.I) (hn : φ (N (P 0) (P 0)) = 0)
    (eq : ∀ᶠ x in 𝓝 (0 : ℝ), T (L x) (P x) + (W x - w) • B (P x) +
      (x * L x) • N (P x) (P x) = 0)
    (g : ℂ)
    (hg : ∀ p : E, T l p = -(l • N (P 0) (P 0)) →
      g = l • φ (N p (P 0) + N (P 0) p)) :
    Tendsto (fun x : ℝ =>
      (x ^ 2 • g - (L x - l) • m + (W x - w) • Complex.I) / (x : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  subst l w
  have hfirst := projected_first N T B L W P al aw ev hp hT eq
  rw [hg _ hfirst]
  obtain ⟨A, aA, hA⟩ := square_analytic al (ev.mono fun _ h => h.1)
  obtain ⟨C, aC, hC⟩ := square_analytic aw (ev.mono fun _ h => h.2)
  have hA0 : A 0 = L 0 := by simpa using hA.self_of_nhds
  have hC0 : C 0 = W 0 := by simpa using hC.self_of_nhds
  have qL := square_quotient (L := L) (hA.mono fun _ h => h.symm) hA0
    aA.differentiableAt.hasDerivAt
  have qW := square_quotient (L := W) (hC.mono fun _ h => h.symm) hC0
    aC.differentiableAt.hasDerivAt
  exact projected_limit N φ T B L W P _ _ _ _ m _ qL qW rfl al.continuousAt
    hp.hasDerivAt hT hφ hm hb hn (eq.filter_mono nhdsWithin_le_nhds)

#print axioms projection_join

end Karman.Wake
