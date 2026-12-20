import Karman.BlockRoot

/-! Differentiability of the scalar obtained by testing a projected pencil residual. -/

namespace Karman.Wake

open scoped Topology

/-- The moving test and trial determine the scalar germ at the translated center. -/
theorem projected_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L M : E →L[ℂ] E) (P : ℂ → E) (z : ℂ → E →L[ℂ] ℂ) (j : ℂ → ℂ) (t0 : ℂ)
    (hp : DifferentiableAt ℂ P 0) (hz : DifferentiableAt ℂ z 0)
    (hj : (fun t => j (t0 + t)) =ᶠ[𝓝 0] fun t => z t (L (P t) + t • M (P t))) :
    DifferentiableAt ℂ j t0 := by
  have h := (hz.clm_apply (pencil_deriv L M P hp).differentiableAt).congr_of_eventuallyEq hj
  simpa only [differentiableAt_comp_add_left, add_zero] using h

/-- The pencil, trial and test may vary with the center throughout the set. -/
theorem projected_scalar_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (j : ℂ → ℂ) (S : Set ℂ)
    (h : ∀ t0 ∈ S, ∃ (L M : E →L[ℂ] E) (P : ℂ → E) (z : ℂ → E →L[ℂ] ℂ),
      DifferentiableAt ℂ P 0 ∧ DifferentiableAt ℂ z 0 ∧
      (fun t => j (t0 + t)) =ᶠ[𝓝 0] fun t => z t (L (P t) + t • M (P t))) :
    DifferentiableOn ℂ j S := by
  intro t0 ht
  obtain ⟨L, M, P, z, hp, hz, hj⟩ := h t0 ht
  exact (projected_scalar L M P z j t0 hp hz hj).differentiableWithinAt

#print axioms projected_scalar
#print axioms projected_scalar_on

end Karman.Wake
