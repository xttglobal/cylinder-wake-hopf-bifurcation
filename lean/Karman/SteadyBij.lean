import Karman.SteadyIndex
import Karman.SteadyJoin

/-! Bijectivity of the steady operator and its consequence for the PDE kernel. -/

namespace Karman.Wake

open MeasureTheory

/-- Fixed points provide the dense set of forcings needed for surjectivity.
The index identity then makes the kernel trivial. -/
theorem steady_bij {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (S : Set F) (hs : Dense S)
    (hclosed : IsClosed (Set.range T)) (hi : Module.finrank ℝ (LinearMap.ker T.toLinearMap) =
      Module.finrank ℝ (F ⧸ LinearMap.range T.toLinearMap))
    [FiniteDimensional ℝ (LinearMap.ker T.toLinearMap)]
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
    (lift : ∀ f ∈ S, ∀ x, R f x = x → T (sol f x) = f) : Function.Bijective T := by
  have hsolve : ∀ f ∈ S, ∃ x, T x = f := by
    intro f hf
    obtain ⟨x, hx⟩ := (linear_solve U V (R f) hd hu hv (hΔ f hf)).exists
    exact ⟨sol f x, lift f hf x hx⟩
  have hsurj : Function.Surjective T :=
    hs.induction (P := fun f => f ∈ Set.range T) hsolve hclosed
  haveI : Subsingleton (F ⧸ LinearMap.range T.toLinearMap) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hsurj)
  have hker : LinearMap.ker T.toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp (hi.trans Module.finrank_zero_of_subsingleton)
  exact ⟨LinearMap.ker_eq_bot.mp hker, hsurj⟩

/-- A graph representation transfers injectivity to the homogeneous steady equation. -/
theorem h1_bij {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (hbij : Function.Bijective T)
    {l q : ℝ} {u : Jet ℝ}
    (hgraph : ∀ v, X₀ q v → ∀ p : Pressure ℝ, D1 q p → lin l u v =ᵐ[dx] p.grad →
      ∃ x, T x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)) : H1 q l u := by
  intro v hv p hp heq
  obtain ⟨x, hx, hzero⟩ := hgraph v hv p hp heq
  exact hzero (hbij.1 (hx.trans (map_zero T).symm))

#print axioms steady_bij
#print axioms h1_bij

end Karman.Wake
