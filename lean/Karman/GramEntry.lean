import Karman.GramBasis
import Karman.GramMonomial

namespace Karman.Wake

open MeasureTheory

/-- The polynomial with coefficient list `L[i]` in `cert2.py`'s `quad`. -/
noncomputable def gramPoly (z : Fin 18 → ℝ) (i : Fin 18) : Polynomial ℝ :=
  (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))) *
    Polynomial.C ((∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹)

/-- The moment sum minus the diagonal weight, denoted by `m` in `quad`. -/
noncomputable def gramEntry (z w : Fin 18 → ℝ) (i j : Fin 18) : ℝ :=
  (∑ k ∈ Finset.range 18, (gramPoly z i).coeff k * ∑ l ∈ Finset.range 18,
    (gramPoly z j).coeff l * (1 / ((k : ℝ) + l + 1))) - (if i = j then w i else 0)

/-- The coefficient formula gives the Gram discrepancy required by `cylinder_grid`. -/
theorem gram_entry (z w : Fin 18 → ℝ) (hz : Function.Injective z) (i j : Fin 18) :
    gramEntry z w i j = (∫ t in Set.Icc (0 : ℝ) 1, (Lagrange.basis Finset.univ z i).eval t *
      (Lagrange.basis Finset.univ z j).eval t) - if i = j then w i else 0 := by
  obtain ⟨hi, di⟩ := gram_basis z hz i
  obtain ⟨hj, dj⟩ := gram_basis z hz j
  unfold gramEntry gramPoly
  rw [gram_monomial _ _ di dj, hi, hj]

/-- Symmetry permits summing the squared discrepancy over the upper triangle. -/
theorem gram_symmetry (z w : Fin 18 → ℝ) (hz : Function.Injective z) (i j : Fin 18) :
    gramEntry z w i j = gramEntry z w j i := by
  rw [gram_entry z w hz i j, gram_entry z w hz j i]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm _ _)
  · by_cases h : i = j
    · subst j
      rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

#print axioms gram_entry
#print axioms gram_symmetry

end Karman.Wake
