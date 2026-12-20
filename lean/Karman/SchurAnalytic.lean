import Karman.SchurTrial

/-! Analyticity of corrected trials and their scalar Schur residuals. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Any correction solving the projected equation near zero agrees locally with
the analytic correction, so the corrected trial is analytic. -/
theorem schur_analytic {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L M : E →L[ℂ] E) (ι : F →L[ℂ] E) (Q : E →L[ℂ] G)
    (hb : Function.Bijective (Q.comp (L.comp ι)))
    (u : ℂ → E) (ha : AnalyticAt ℂ u 0) (x : ℂ → F)
    (hx : ∀ᶠ t in 𝓝 (0 : ℂ), Q ((L + t • M) (u t - ι (x t))) = 0) :
    AnalyticAt ℂ (fun t => u t - ι (x t)) 0 := by
  obtain ⟨y, hy, hsol⟩ := schur_trial L M ι Q hb u ha
  have hyx : y =ᶠ[𝓝 0] x := by
    filter_upwards [hsol, hx] with t ht hxt
    exact (ht.2 (x t) hxt).symm
  exact ha.sub ((ι.analyticAt _).comp (hy.congr hyx))

/-- Pairing an analytic residual with an analytic functional gives an
analytic scalar at the original parameter center. -/
theorem schur_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L M : E →L[ℂ] E) (p : ℂ → E) (z : ℂ → E →L[ℂ] ℂ) (j : ℂ → ℂ) (t₀ : ℂ)
    (hp : AnalyticAt ℂ p 0) (hz : AnalyticAt ℂ z 0)
    (he : (fun t => j (t₀ + t)) =ᶠ[𝓝 0] fun t => z t (L (p t) + t • M (p t))) :
    AnalyticAt ℂ j t₀ := by
  have hr : AnalyticAt ℂ (fun t => L (p t) + t • M (p t)) 0 :=
    ((L.analyticAt _).comp hp).add (analyticAt_id.smul ((M.analyticAt _).comp hp))
  have hj : AnalyticAt ℂ (fun t => j (t₀ + t)) 0 :=
    (((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ hz hr).congr he.symm
  simpa only [zero_add, add_sub_cancel] using hj.comp_sub t₀

#print axioms schur_analytic
#print axioms schur_scalar

end Karman.Wake
