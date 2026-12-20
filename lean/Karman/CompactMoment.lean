import Karman.GramMonomial

namespace Karman.Wake

open MeasureTheory

/-- The unit-interval Gram form applied to the coefficients of a scaled cell polynomial. -/
noncomputable def compactMoment (P : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range 18, P.coeff k * ∑ j ∈ Finset.range 18,
    P.coeff j * (1 / ((k : ℝ) + j + 1))

theorem compact_moment (P : Polynomial ℝ) (hp : P.degree < 18) :
    (∫ t in Set.Icc (0 : ℝ) 1, P.eval t ^ 2) = compactMoment P ∧ 0 ≤ compactMoment P := by
  have h : (∫ t in Set.Icc (0 : ℝ) 1, P.eval t ^ 2) = compactMoment P := by
    simpa only [sq, compactMoment] using gram_monomial P P hp hp
  refine ⟨h, ?_⟩
  rw [← h]
  exact integral_nonneg fun t => sq_nonneg (P.eval t)

#print axioms compact_moment

end Karman.Wake
