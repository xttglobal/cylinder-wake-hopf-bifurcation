import Karman.CompactAxis
import Karman.CompactExp
import Karman.CompactTensor

namespace Karman.Wake

open MeasureTheory

/-- Bound the sum of the weighted cell integrals using the radial weight at each
left endpoint and the two families of polynomial moments. -/
theorem compact_radial {ι κ : Type} [Fintype ι] [Fintype κ] (P : ι → Polynomial ℝ)
    (Q : κ → Polynomial ℝ) (hp : ∀ i, (P i).degree < 18) (hq : ∀ j, (Q j).degree < 18)
    (z h : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (hh : ∀ i, 0 ≤ h i)
    (d : ℝ) (v : ι × κ → ℝ)
    (he : ∀ i j, v (i, j) = ∫ t in Set.Icc (0 : ℝ) 1, ∫ u in Set.Icc (0 : ℝ) 1,
      d ^ 2 * (Real.exp (-2 * (z i + h i * t)) * (P i).eval t ^ 2) * (Q j).eval u ^ 2) :
    (∑ c, v c) ≤ d ^ 2 * ((∑ i, 1 / (1 + z i / 32) ^ 64 * compactMoment (P i)) *
      (∑ j, compactMoment (Q j))) := by
  refine compact_axis (fun i => Real.exp (-2 * z i)) (fun i => 1 / (1 + z i / 32) ^ 64)
    (fun i => compactMoment (P i)) (fun j => compactMoment (Q j)) d v
    (fun i => (compact_moment (P i) (hp i)).2) (fun j => (compact_moment (Q j) (hq j)).2)
    (fun i => compact_exp (z i) (hz i)) ?_
  intro i j
  rw [he i j]
  refine compact_tensor (P i) (Q j) (hp i) (hq j)
    (fun t => Real.exp (-2 * (z i + h i * t))) (by fun_prop) (Real.exp (-2 * z i)) ?_ d
  intro t ht
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (le_add_of_nonneg_right (mul_nonneg (hh i) ht.1)) (by norm_num))

#print axioms compact_radial

end Karman.Wake
