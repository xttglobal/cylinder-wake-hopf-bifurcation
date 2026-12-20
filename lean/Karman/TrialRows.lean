import Karman.IncRoot

namespace Karman.Wake

/-- The trial sum in `../karmannear/tools/meanscalar.py` bounds the combined
residual from two tests on each ring, given their squared norm estimates. -/
theorem trial_rows (z b : ℝ)
    (data : ∃ (n : ℕ) (x y a c d e : Fin n → ℝ),
      z = ∑ i, (x i + y i) ∧ b = ∑ i, (incRoot (a i*d i)+incRoot (c i*e i)) ∧
      ∀ i, (x i)^2 ≤ a i*d i ∧ (y i)^2 ≤ c i*e i) : |z| ≤ b := by
  obtain ⟨n, x, y, a, c, d, e, rfl, rfl, rows⟩ := data
  have bound {u v : ℝ} (h : u ^ 2 ≤ v) : |u| ≤ incRoot v := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt h).trans (sqrt_incRoot v)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  exact (abs_add_le _ _).trans (add_le_add (bound (rows i).1) (bound (rows i).2))

#print axioms trial_rows

end Karman.Wake
