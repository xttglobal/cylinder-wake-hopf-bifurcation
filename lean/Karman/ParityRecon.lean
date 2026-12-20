import Karman.Statement

namespace Karman.Wake
open MeasureTheory Filter

/-- Linear reconstruction transfers a common scalar factor of both parity coordinates
to the velocity field almost everywhere. -/
theorem parity_recon {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (V : Jet ℂ → E) (Yo : Jet ℂ → G)
    (U : E →ₗ[ℂ] Field ℂ) (Y : G →ₗ[ℂ] Field ℂ)
    (h : ∀ v, Z v → v.u =ᵐ[dx] U (V v) + Y (Yo v)) :
    ∀ v w, Z v → Z w → ∀ c : ℂ, V w = c • V v → Yo w = c • Yo v → w.u =ᵐ[dx] c • v.u := by
  intro v w hv hw c hV hYo
  refine (h w hw).trans ?_
  rw [hV, hYo, map_smul, map_smul, ← smul_add]
  exact (h v hv).symm.fun_comp (fun z => c • z)

#print axioms parity_recon

end Karman.Wake
