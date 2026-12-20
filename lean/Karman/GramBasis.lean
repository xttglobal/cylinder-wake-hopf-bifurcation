import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange

namespace Karman.Wake

/-- The numerator and common denominator formed in `cert2.py`'s `quad` give
the degree-at-most-17 Lagrange polynomial used in the Gram entries of `gram_line`. -/
theorem gram_basis (z : Fin 18 → ℝ) (hz : Function.Injective z) (i : Fin 18) :
    Lagrange.basis Finset.univ z i =
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))) *
        Polynomial.C ((∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹) ∧
    (Lagrange.basis Finset.univ z i).degree < 18 := by
  constructor
  · simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib]
    rw [← map_prod, Finset.prod_inv_distrib, mul_comm]
  · rw [Lagrange.degree_basis hz.injOn (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (show (18 : ℕ) - 1 < 18 by decide)

#print axioms gram_basis

end Karman.Wake
