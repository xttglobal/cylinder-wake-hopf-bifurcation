import Karman.Statement

namespace Karman.Wake
open MeasureTheory Filter

theorem mean_pressure {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : X →L[ℝ] F) (q l : ℝ) (u : Jet ℝ) (m : X → Jet ℝ)
    (P : F →ₗ[ℝ] Field ℝ)
    (h : ∀ x, ∃ p : Pressure ℝ, D1 q p ∧ ∀ᵐ y ∂dx, ∀ i,
      P (T x) y i = -lin l u (m x) y i + p.grad y i)
    (x : X) (hx : T x = 0) :
    ∃ p : Pressure ℝ, D1 q p ∧ lin l u (m x) =ᵐ[dx] p.grad := by
  obtain ⟨p, hp, he⟩ := h x
  rw [hx, map_zero] at he
  refine ⟨p, hp, ?_⟩
  filter_upwards [he] with y hy
  funext i
  exact neg_add_eq_zero.mp (hy i).symm

#print axioms mean_pressure

end Karman.Wake
