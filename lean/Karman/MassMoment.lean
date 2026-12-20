import Karman.GramMonomial

namespace Karman.Wake

open MeasureTheory

/-- The unit-interval mass matrix entry for two polynomials of degree below 18. -/
noncomputable def massMoment (P Q : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range 18, P.coeff k * ∑ j ∈ Finset.range 18,
    Q.coeff j * (1 / ((k : ℝ) + j + 1))

theorem mass_moment (P Q : Polynomial ℝ) (hp : P.degree < 18) (hq : Q.degree < 18) :
    (∫ t in Set.Icc (0 : ℝ) 1, P.eval t * Q.eval t) = massMoment P Q :=
  gram_monomial P Q hp hq

/-- The mass entry for scaled tensor products factors into the two axis moments. -/
theorem mass_product (P Q S T : Polynomial ℝ) (a b : ℝ) (hp : P.degree < 18) (hq : Q.degree < 18)
    (hs : S.degree < 18) (ht : T.degree < 18) :
    (∫ t in Set.Icc (0 : ℝ) 1, ∫ u in Set.Icc (0 : ℝ) 1,
      (a * P.eval t * S.eval u) * (b * Q.eval t * T.eval u)) =
      a * b * massMoment P Q * massMoment S T := by
  have h (t u : ℝ) :
      (a * P.eval t * S.eval u) * (b * Q.eval t * T.eval u) =
        a * b * (P.eval t * Q.eval t) * (S.eval u * T.eval u) := by ac_rfl
  simp only [h, integral_const_mul, integral_mul_const, mass_moment P Q hp hq,
    mass_moment S T hs ht]

#print axioms mass_moment
#print axioms mass_product

end Karman.Wake
