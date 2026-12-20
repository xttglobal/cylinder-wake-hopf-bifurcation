import Karman.Statement
import Mathlib.Analysis.InnerProductSpace.Continuous

namespace Karman.Wake
open MeasureTheory

/-- A projected coordinate tested against a dense set vanishes on a.e. zero velocity. -/
theorem velocity_null {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : Jet ℂ → E) (S : Set E) (hS : Dense S)
    (h : ∀ v, Z v → ∀ y ∈ S, ∃ g : Point → (Idx → ℂ),
      inner ℂ y (V v) = ∫ x, ∑ i, star (g x i) * v.u x i ∂dx) :
    ∀ v, Z v → v.u =ᵐ[dx] 0 → V v = 0 := by
  intro v hv hu
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine hS.induction (P := fun y => inner ℂ y (V v) = 0) ?_ ?_ (V v)
  · intro y hy
    obtain ⟨g, hg⟩ := h v hv y hy
    calc
      inner ℂ y (V v) = ∫ x, ∑ i, star (g x i) * v.u x i ∂dx := hg
      _ = ∫ _ : Point, (0 : ℂ) ∂dx := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        simp [hx]
      _ = 0 := integral_zero _ _
  · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

#print axioms velocity_null

end Karman.Wake
