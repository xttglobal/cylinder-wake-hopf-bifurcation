import Karman.IncTri

namespace Karman.Wake

open Real MeasureTheory

/-- Apply the three-profile bound when only majorants of the squares have known integrals. -/
theorem inc_mtri (f g h p G H P : ℝ → ℝ) (a b c A B C : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hg : (0 < ∫ y, G y) ∧ (∫ y, G y) ≤ A^2)
    (hh : (0 < ∫ y, H y) ∧ (∫ y, H y) ≤ B^2)
    (hp : (0 < ∫ y, P y) ∧ (∫ y, P y) ≤ C^2)
    (he : ∀ y, g y ^ 2 ≤ G y ∧ h y ^ 2 ≤ H y ∧ p y ^ 2 ≤ P y)
    (hf : ∀ y, |f y| ≤ a*g y+b*h y+c*p y) :
    √(∫ y, f y ^ 2) ≤ a*A+b*B+c*C := by
  have sq_root (u U : ℝ → ℝ) (hu : ∀ y, u y ^ 2 ≤ U y) :
      (fun y => (√(U y)) ^ 2) = U :=
    funext fun y => sq_sqrt ((sq_nonneg _).trans (hu y))
  have eG := sq_root g G (fun y => (he y).1)
  have eH := sq_root h H (fun y => (he y).2.1)
  have eP := sq_root p P (fun y => (he y).2.2)
  refine inc_tri f (fun y => √(G y)) (fun y => √(H y)) (fun y => √(P y))
    a b c A B C ha hb hc hA hB hC ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [eG]
    exact hg.2
  · rw [eH]
    exact hh.2
  · rw [eP]
    exact hp.2
  · rw [eG]
    exact Integrable.of_integral_ne_zero hg.1.ne'
  · rw [eH]
    exact Integrable.of_integral_ne_zero hh.1.ne'
  · rw [eP]
    exact Integrable.of_integral_ne_zero hp.1.ne'
  · intro y
    obtain ⟨h₁, h₂, h₃⟩ := he y
    exact (hf y).trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le h₁) ha)
        (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le h₂) hb))
      (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le h₃) hc))

#print axioms inc_mtri

end Karman.Wake
