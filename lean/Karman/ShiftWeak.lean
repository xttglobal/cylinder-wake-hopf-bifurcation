import Karman.Statement
import Mathlib.Analysis.InnerProductSpace.Defs

namespace Karman.Wake

open MeasureTheory

/-- Subtract the forcing from the shifted equation and project away the pressure gradient. -/
theorem shift_weak {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (l : ℝ) (u : Jet ℝ) (z : ℂ) (K N W : E →L[ℂ] E) (V : Jet ℂ → E)
    (P : Field ℂ → E)
    (hp : ∀ f, ∀ p : Pressure ℂ, D1 2 p → f =ᵐ[dx] p.grad → P f = 0)
    (h : ∀ v w, Z v → Z w → H₂ v.u → H₂ w.u →
      P (fun x k => lin l u v x k - z * v.u x k - w.u x k) =
        K (V v) + z • N (V v) + (l : ℂ) • W (V v) + N (V w)) :
    ∀ v w, Z w → Shifted l u z v w.u →
      K (V v) + z • N (V v) + (l : ℂ) • W (V v) = -N (V w) := by
  intro v w hw hs
  obtain ⟨hv, hv₂, hw₂, p, hp₂, heq⟩ := hs
  apply eq_neg_of_add_eq_zero_left
  rw [← h v w hv hw hv₂ hw₂]
  apply hp _ p hp₂
  filter_upwards [heq] with x hx
  funext k
  rw [hx k, add_sub_cancel_left]

#print axioms shift_weak

end Karman.Wake
