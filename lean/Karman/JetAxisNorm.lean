import Karman.JetPoly
import Mathlib.Analysis.Complex.Basic

namespace Karman.Wake

open JetData

private theorem jet_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ℕ → E) (a : ℕ → ℝ) {s t : ℂ} {S T : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ T)
    (hv : ∀ i ∈ Finset.range 13, ‖v i‖ ≤ a i) :
    ‖∑ i ∈ Finset.range 13, monoC s t i • v i‖ ≤
      ∑ i ∈ Finset.range 13, mon S T i * a i := by
  apply norm_sum_le_of_le
  intro i hi
  rw [norm_smul]
  have hm := norm_monoC_le hs ht i
  exact mul_le_mul hm (hv i hi) (norm_nonneg _) ((norm_nonneg _).trans hm)

/-- On the axis only the terms of second degree zero contribute. -/
theorem jet_axis_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ℕ → E) (a : ℕ → ℝ) (s : ℂ) (hs : ‖s‖ ≤ 1)
    (hv : ∀ i ∈ Finset.range 13, ‖v i‖ ≤ a i) :
    ‖∑ i ∈ Finset.range 13, monoC s 0 i • v i‖ ≤
      ∑ i ∈ Finset.range 13, if (degree i).2 = 0 then a i else 0 := by
  simpa only [mon, one_pow, one_mul, zero_pow_eq, ite_mul, zero_mul] using
    jet_norm_le v a hs (norm_zero (E := ℂ)).le hv

/-- On the closed unit bidisc each monomial has norm at most one. -/
theorem jet_unit_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ℕ → E) (a : ℕ → ℝ) (s t : ℂ) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hv : ∀ i ∈ Finset.range 13, ‖v i‖ ≤ a i) :
    ‖∑ i ∈ Finset.range 13, monoC s t i • v i‖ ≤ ∑ i ∈ Finset.range 13, a i := by
  simpa only [mon, one_pow, one_mul] using jet_norm_le v a hs ht hv

#print axioms jet_axis_norm
#print axioms jet_unit_norm

end Karman.Wake
