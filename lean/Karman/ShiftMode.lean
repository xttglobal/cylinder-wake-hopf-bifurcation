import Karman.WeakSimple

namespace Karman.Wake
open MeasureTheory Filter

theorem shift_mode {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : X →L[ℝ] F) (k : ℕ) (l w : ℝ) (u : Jet ℝ) (G : X → Jet ℂ)
    (P : F →ₗ[ℝ] Field ℂ) (hZ : ∀ x, Z (G x) ∧ H₂ (G x).u)
    (h : ∀ x, ∃ p : Pressure ℂ, D1 2 p ∧ ∀ᵐ y ∂dx, ∀ i,
      P (T x) y i = (k : ℂ) * (w : ℂ) * Complex.I * (G x).u y i -
          lin l u (G x) y i + p.grad y i)
    (x : X) (hx : T x = 0) :
    Shifted l u (k * ((w : ℂ) * Complex.I)) (G x) 0 := by
  obtain ⟨p, hp, he⟩ := h x
  rw [hx, map_zero] at he
  refine ⟨(hZ x).1, (hZ x).2, h2_zero, p, hp, ?_⟩
  filter_upwards [he] with y hy
  intro i
  have hi := hy i
  simp only [Pi.zero_apply, zero_add, mul_assoc] at hi ⊢
  rw [sub_add_eq_add_sub, eq_comm, sub_eq_zero] at hi
  rw [← hi, add_sub_cancel_left]

#print axioms shift_mode

end Karman.Wake
