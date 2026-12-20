import Karman.IncRoot

namespace Karman.Wake

/-- Combine the nine interior cell estimates using the total squared norm
of the test field and the rounded norm of the cell coefficients. -/
theorem force_cells (z d : ℝ) (a : Fin 9 → ℝ) (hd : 0 ≤ d)
    (data : ∃ u v : Fin 9 → ℝ, z = ∑ i, u i ∧ (∀ i, |u i| ≤ a i * v i) ∧
      (∑ i, (v i)^2) ≤ d^2) : |z| ≤ incRoot (∑ i, (a i)^2) * d := by
  obtain ⟨u, v, rfl, hu, hv⟩ := data
  calc
    |∑ i, u i| ≤ ∑ i, |u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, a i * v i := Finset.sum_le_sum fun i _ => hu i
    _ ≤ Real.sqrt (∑ i, (a i)^2) * Real.sqrt (∑ i, (v i)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a v
    _ ≤ Real.sqrt (∑ i, (a i)^2) * d :=
      mul_le_mul_of_nonneg_left ((Real.sqrt_le_left hd).2 hv) (Real.sqrt_nonneg _)
    _ ≤ incRoot (∑ i, (a i)^2) * d :=
      mul_le_mul_of_nonneg_right (sqrt_incRoot _) hd

#print axioms force_cells

end Karman.Wake
