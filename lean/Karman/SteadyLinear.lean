import Karman.SteadyIndex
import Karman.SteadyJoin

/-! Solvability for dense forcing data and symmetry of a unique fixed point. -/

namespace Karman.Wake

open MeasureTheory

/-- Lifting the fixed point for each forcing in a dense set gives the solvability
needed to eliminate the homogeneous steady kernel by index zero. -/
theorem steady_kernel {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (S : Set F) (hs : Dense S)
    (hclosed : IsClosed (Set.range T)) (hi : Module.finrank ℝ (LinearMap.ker T.toLinearMap) =
      Module.finrank ℝ (F ⧸ LinearMap.range T.toLinearMap))
    [FiniteDimensional ℝ (LinearMap.ker T.toLinearMap)]
    {l q : ℝ} {u : Jet ℝ}
    {A : Type} [MetricSpace A] [CompleteSpace A] [Nonempty A]
    (U V : A → A → ℝ) (R : F → A → A) (sol : F → A → E)
    (hd : ∀ x y, dist x y = max (50 * U x y) (V x y))
    (hu : ∀ x y, 0 ≤ U x y) (hv : ∀ x y, 0 ≤ V x y)
    (hΔ : ∀ f ∈ S, ∀ x y, ∃ e b : ℝ,
      e ≤ U x y + (Box.e : ℝ) * V x y ∧
      b ≤ ((Box.T + Box.T0 * Box.C * Box.slope) : ℝ) * V x y + (Box.u : ℝ) * e ∧
      U (R f x) (R f y) ≤ (Box.b : ℝ) * b ∧
      V (R f x) (R f y) ≤ (Box.C : ℝ) * ((Box.D : ℝ) * b +
        ((Box.D1 + Box.D0 * Box.C * Box.slope) : ℝ) * V x y +
        2 * (Box.K : ℝ) * innerE * e))
    (lift : ∀ f ∈ S, ∀ x, R f x = x → T (sol f x) = f)
    (hgraph : ∀ v, X₀ q v → ∀ p : Pressure ℝ, D1 q p → lin l u v =ᵐ[dx] p.grad →
      ∃ x, T x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)) : H1 q l u := by
  refine h1_dense T S hs hclosed hi ?_ hgraph
  intro f hf
  obtain ⟨x, hx⟩ := (linear_solve U V (R f) hd hu hv (hΔ f hf)).exists
  exact ⟨sol f x, lift f hf x hx⟩

/-- A symmetry commuting with the map on the set fixes its unique fixed point there. -/
theorem symmetric_fixed {A : Type} {s : Set A} (F R : A → A)
    (h : ∃! x, x ∈ s ∧ F x = x) (hs : Set.MapsTo R s s)
    (hc : ∀ x ∈ s, F (R x) = R (F x)) {x} (hx : x ∈ s) (hf : F x = x) : R x = x :=
  h.unique ⟨hs hx, (hc x hx).trans (congrArg R hf)⟩ ⟨hx, hf⟩

#print axioms steady_kernel
#print axioms symmetric_fixed

end Karman.Wake
