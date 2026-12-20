import Karman.DoubleCharge
import Karman.DoubleData

namespace Karman.Wake

/-- The recorded charge covers the inner product with the second index in the first slot. -/
theorem double_charged {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (D : DoubleData) (X V : Fin 10 → G)
    (hn : ∀ i, ‖V i‖ ≤ D.n i) (he : ∀ i, ‖X i - V i‖ ≤ D.e i)
    (i j : Fin 10) (k : Fin 8)
    (hj : ‖inner ℂ (V j) (V i) - D.J k‖ ≤ 1e-8 * D.n i * D.n j) :
    ‖inner ℂ (X j) (X i) - D.J k‖ ≤ D.charge i j := by
  rw [mul_right_comm (1e-8 : ℝ)] at hj
  have h := double_charge (X j) (X i) (V j) (V i) (D.J k) _ _ _ _
    (hn j) (hn i) (he j) (he i) hj
  have h' : ‖inner ℂ (X j) (X i) - D.J k‖ ≤
      D.n i * D.e j + D.e i * (D.n j + D.e j) + 1e-8 * D.n i * D.n j :=
    h.trans_eq (by ring)
  unfold DoubleData.charge
  exact h'.trans (le_add_of_le_of_nonneg
    (le_mul_of_one_le_left ((norm_nonneg _).trans h') (by norm_num)) (by norm_num))

#print axioms double_charged

end Karman.Wake
