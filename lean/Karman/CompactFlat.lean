import Karman.CompactRadial

namespace Karman.Wake

open MeasureTheory

/-- Setting both radial parameters to zero gives the unweighted cell bound. -/
theorem compact_flat {ι κ : Type} [Fintype ι] [Fintype κ] (P : ι → Polynomial ℝ)
    (Q : κ → Polynomial ℝ) (hp : ∀ i, (P i).degree < 18) (hq : ∀ j, (Q j).degree < 18)
    (d : ℝ) (v : ι × κ → ℝ)
    (he : ∀ i j, v (i, j) = ∫ t in Set.Icc (0 : ℝ) 1, ∫ u in Set.Icc (0 : ℝ) 1,
      d ^ 2 * (P i).eval t ^ 2 * (Q j).eval u ^ 2) :
    (∑ c, v c) ≤ d ^ 2 * ((∑ i, compactMoment (P i)) * (∑ j, compactMoment (Q j))) := by
  simpa only [zero_div, add_zero, one_pow, div_one, one_mul] using
    compact_radial P Q hp hq (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
      d v (by simpa only [zero_mul, add_zero, mul_zero, Real.exp_zero, one_mul] using he)

#print axioms compact_flat

end Karman.Wake
