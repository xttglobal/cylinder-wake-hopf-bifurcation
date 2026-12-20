import Karman.JointElim

/-! Lift the reduced quadratic bound to a trial vector and stress witness. -/

namespace Karman.Wake

variable {E F G H : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Use the same eliminated variable in the stress identity and in the joint bound. -/
theorem joint_lift (B : E →L[ℂ] E) (Λ : E →L[ℂ] F) (P : E →L[ℂ] H) (m : E → ℝ)
    (f : F →L[ℂ] ℂ) (X : G ≃ₗ[ℂ] G) (Z : F →ₗ[ℂ] G) (S : F →L[ℂ] F) (b e : ℝ) (p q : ℝ)
    (v : F → G → E) (T : F → G → H)
    (hid : ∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w))
    (hj : ∀ x y, ‖T x y‖^2 + (p * ‖v x y‖)^2 + (q * m (v x y))^2 ≤
      ‖X y + Z x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2)
    (hs : ∀ x, f x = 0 → 0 ≤ (inner ℂ x (((b-e : ℝ) • ContinuousLinearMap.id ℂ F - S) x)).re)
    (c : ℝ) (hb : b ≤ c) :
    ∀ x, f x = 0 → ∃ v s, (∀ w, inner ℂ x (Λ w) - inner ℂ (B v) w = inner ℂ s (P w)) ∧
      ‖s‖^2 + (p * ‖v‖)^2 + (q * m v)^2 ≤ c * ‖x‖^2 := by
  obtain ⟨Y, hY⟩ := joint_elim X Z S f
    (fun x y => ‖T x y‖^2 + (p * ‖v x y‖)^2 + (q * m (v x y))^2) b e hj hs
  intro x hx
  exact ⟨v x (Y x), T x (Y x), hid x (Y x),
    (hY x hx).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖x‖))⟩

/-- A bound on the whole reduced space gives witnesses for every input. -/
theorem joint_all (B : E →L[ℂ] E) (Λ : E →L[ℂ] F) (P : E →L[ℂ] H) (m : E → ℝ)
    (X : G ≃ₗ[ℂ] G) (Z : F →ₗ[ℂ] G) (S : F →L[ℂ] F) (b e : ℝ) (p q : ℝ)
    (v : F → G → E) (T : F → G → H)
    (hid : ∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w))
    (hj : ∀ x y, ‖T x y‖^2 + (p * ‖v x y‖)^2 + (q * m (v x y))^2 ≤
      ‖X y + Z x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2)
    (hs : ∀ x, 0 ≤ (inner ℂ x (((b-e : ℝ) • ContinuousLinearMap.id ℂ F - S) x)).re)
    (c : ℝ) (hb : b ≤ c) :
    ∀ x, ∃ v s, (∀ w, inner ℂ x (Λ w) - inner ℂ (B v) w = inner ℂ s (P w)) ∧
      ‖s‖^2 + (p * ‖v‖)^2 + (q * m v)^2 ≤ c * ‖x‖^2 := by
  intro x
  exact joint_lift B Λ P m 0 X Z S b e p q v T hid hj (fun z _ => hs z) c hb x rfl

#print axioms joint_lift
#print axioms joint_all

end Karman.Wake
