import Karman.Statement

/-! Removing the pressure gradient from the steady equation and its linearization. -/

namespace Karman.Wake

open MeasureTheory

/-- A projection annihilating pressure gradients kills the steady residual. -/
theorem steady_project {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Field ℝ → F) (q : ℝ)
    (hp : ∀ f, ∀ p : Pressure ℝ, D1 q p → f =ᵐ[dx] p.grad → P f = 0)
    (l : ℝ) (s : Flow) (hs : Steady q l s) :
    P (fun x k => lap s.vel x k + l * (s.vel.d 0 x k - conv s.vel.u s.vel x k)) = 0 := by
  apply hp _ s.pr hs.2.1
  filter_upwards [hs.2.2.2.2.2] with x hx
  exact funext hx

/-- The graph of the projected linearization lifts homogeneous solutions to the kernel of T. -/
theorem steady_graph {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Field ℝ → F) (q : ℝ)
    (hp : ∀ f, ∀ p : Pressure ℝ, D1 q p → f =ᵐ[dx] p.grad → P f = 0)
    (l : ℝ) (u : Jet ℝ) (T : E →L[ℝ] F)
    (h : ∀ v, X₀ q v → ∃ x, T x = P (lin l u v) ∧ (x = 0 → v.u =ᵐ[dx] 0)) :
    ∀ v, X₀ q v → ∀ p : Pressure ℝ, D1 q p → lin l u v =ᵐ[dx] p.grad →
      ∃ x, T x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0) := by
  intro v hv p hgrad heq
  obtain ⟨x, hx, hzero⟩ := h v hv
  exact ⟨x, hx.trans (hp _ p hgrad heq), hzero⟩

#print axioms steady_project
#print axioms steady_graph

end Karman.Wake
