import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Phase representatives and half-period cancellation -/

namespace Karman.Wake

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Rotating through the argument of the two phase coordinates leaves a
nonnegative multiple of the distinguished vector modulo their common kernel. -/
theorem phase_rep (v : X) (ι : Z →L[ℝ] X) (P Q : X →L[ℝ] ℝ)
    (hp : P v = 1) (hq : Q v = 0)
    (hz : ∀ y, P y = 0 → Q y = 0 → ∃ z, ι z = y)
    (R : ℝ → X → X)
    (hr : ∀ t y, P (R t y) = Real.cos t * P y + Real.sin t * Q y)
    (hs : ∀ t y, Q (R t y) = Real.cos t * Q y - Real.sin t * P y) (y : X) :
    ∃ (x θ : ℝ) (z : Z), 0 ≤ x ∧ P y = x * Real.cos θ ∧ Q y = x * Real.sin θ ∧
      R θ y = x • v + ι z := by
  let w : ℂ := ⟨P y, Q y⟩
  have hP : P y = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
  have hQ : Q y = ‖w‖ * Real.sin w.arg := (Complex.norm_mul_sin_arg w).symm
  have h₁ : P (R w.arg y - ‖w‖ • v) = 0 := by
    rw [map_sub, hr, map_smul, smul_eq_mul, hp, mul_one, hP, hQ,
      mul_left_comm (Real.cos w.arg) ‖w‖, mul_left_comm (Real.sin w.arg) ‖w‖,
      ← mul_add, ← sq, ← sq, Real.cos_sq_add_sin_sq, mul_one, sub_self]
  have h₂ : Q (R w.arg y - ‖w‖ • v) = 0 := by
    rw [map_sub, hs, map_smul, hq, smul_zero, sub_zero, hP, hQ]
    ring
  obtain ⟨z, hz'⟩ := hz _ h₁ h₂
  refine ⟨‖w‖, w.arg, z, norm_nonneg _, hP, hQ, ?_⟩
  rw [hz', add_sub_cancel]

/-- The sum with a half-period translate has both phase coordinates zero. -/
theorem half_range (ι : Z →L[ℝ] X) (P Q : X →L[ℝ] ℝ)
    (hz : ∀ y, P y = 0 → Q y = 0 → ∃ z, ι z = y)
    (R : ℝ → X → X)
    (hr : ∀ t y, P (R t y) = Real.cos t * P y + Real.sin t * Q y)
    (hs : ∀ t y, Q (R t y) = Real.cos t * Q y - Real.sin t * P y) (y : X) :
    ∃ z, y + R Real.pi y = ι z := by
  obtain ⟨z, hz'⟩ := hz (y + R Real.pi y) (by simp [hr]) (by simp [hs])
  exact ⟨z, hz'.symm⟩

#print axioms phase_rep
#print axioms half_range

end Karman.Wake
