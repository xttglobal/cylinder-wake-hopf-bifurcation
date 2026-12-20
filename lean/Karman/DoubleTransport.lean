import Karman.DoubleData
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

namespace Karman.Wake

/-- Transport the quadratic residual pairing through the four coefficient identities. -/
theorem double_transport {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (I : E →ₗᵢ[ℂ] G) (h z L b f A U W : E) (u v w r : G) (l : ℝ)
    (hL : ∀ y, inner ℂ L y = inner ℂ r (I y))
    (h₀ : ∀ y, inner ℂ y (b - A - (23.46396844 : ℝ) • U -
      (23.46396844*((23.46396844-LC)/H0)) • W) = inner ℂ (I y) u)
    (h₁ : ∀ y, inner ℂ y (f - U - ((23.46396844-LC)/H0+23.46396844*(1/H0)) • W) =
      inner ℂ (I y) v)
    (h₂ : ∀ y, inner ℂ y ((-(1/H0)) • W) = inner ℂ (I y) w) :
    inner ℂ L h + inner ℂ z (b + (l-23.46396844) • f - A - l • U - (l*((l-LC)/H0)) • W) =
    inner ℂ r (I h) + inner ℂ (I z) (u + (l-23.46396844) • v + ((l-23.46396844)^2) • w) := by
  have he (t : ℝ) :
      b + (l-t) • f - A - l • U - (l*((l-LC)/H0)) • W =
      b - A - t • U - (t*((t-LC)/H0)) • W +
        (l-t) • (f - U - ((t-LC)/H0+t*(1/H0)) • W) + (l-t)^2 • ((-(1/H0)) • W) := by
    simp only [div_eq_mul_inv]
    module
  rw [hL h, he 23.46396844]
  simp only [inner_add_right, inner_smul_right_eq_smul, ← h₀ z, ← h₁ z, ← h₂ z]

#print axioms double_transport

end Karman.Wake
