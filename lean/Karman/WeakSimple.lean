import Karman.Statement
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Transfer simplicity of a weak operator pencil to the shifted wake equation. -/

namespace Karman.Wake
open MeasureTheory Filter

theorem h2_zero : H₂ (0 : Field ℂ) := by
  refine ⟨MemLp.zero, ?_⟩
  intro ε hε
  refine ⟨0, ⟨contDiff_zero_fun, HasCompactSupport.zero, ?_, ?_⟩, ?_⟩
  · rw [tsupport_zero]
    exact Set.empty_subset _
  · intro x
    simp [partialD]
  · simpa [lpNorm] using hε

/-- Lift the weak kernel generator, transfer proportionality of velocities, and
rescale any putative generalized mode to contradict the weak range obstruction. -/
theorem simple_of_weak {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L M : E →L[ℂ] E) (p : E) {l : ℝ} {u : Jet ℝ} {z : ℂ} (V : Jet ℂ → E)
    (hp : p ≠ 0 ∧ (∀ x, L x = 0 → ∃ c : ℂ, x = c • p) ∧ ¬ ∃ x, L x = M p)
    (hL : L p = 0)
    (hs : ∀ x, L x = 0 → ∃ v, Shifted l u z v 0 ∧ V v = x)
    (hz : ∀ v, Z v → v.u =ᵐ[dx] 0 → V v = 0)
    (hc : ∀ v, Shifted l u z v 0 → L (V v) = 0)
    (he : ∀ v w, Z v → Z w → ∀ c : ℂ, V w = c • V v → w.u =ᵐ[dx] c • v.u)
    (hj : ∀ v w, Shifted l u z v 0 → Shifted l u z w v.u →
           ∃ a : ℂ, a ≠ 0 ∧ L (V w) = a • M (V v)) : Simple l u z := by
  obtain ⟨v, hv, hvp⟩ := hs p hL
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · intro hzero
    exact hp.1 (hvp.symm.trans (hz v hv.1 hzero))
  · intro w hw
    obtain ⟨c, hcw⟩ := hp.2.1 (V w) (hc w hw)
    exact ⟨c, he v w hv.1 hw.1 c (by rwa [hvp])⟩
  · rintro ⟨w, hw⟩
    obtain ⟨a, ha, hchain⟩ := hj v w hv hw
    apply hp.2.2
    refine ⟨a⁻¹ • V w, ?_⟩
    rw [map_smul, hchain, inv_smul_smul₀ ha, hvp]

#print axioms h2_zero
#print axioms simple_of_weak

end Karman.Wake
