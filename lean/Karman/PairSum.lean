import Karman.PairData
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Choose

/-! # Derivative and variation bound for the pairing polynomial -/

noncomputable section
namespace Karman.Wake
open JetData

theorem pair_diff (s : ℂ) : Differentiable ℂ (pairModel s) := by
  unfold pairModel
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.fun_sum
  intro j _ t
  exact ((hasDerivAt_pow (pairK i j) t).const_mul
    (pairing 0 i j * s ^ pairN i j)).differentiableAt

/-- Sum the monomial bounds for the variation of the derivative in the second variable. -/
theorem pair_sum (s t : ℂ) (hs : ‖s‖ ≤ 0.028) (h₀ : ‖(pairS : ℂ)‖ ≤ 0.028)
    (ht : ‖t‖ ≤ 0.00402) (hd : ‖s - (pairS : ℂ)‖ ≤ pairDelta) :
    ‖deriv (pairModel s) t - pairSlope‖ ≤ pairVariation := by
  have hm (i j : ℕ) := pair_mono s pairS t (pairing 0 i j) 0.028 0.00402 pairDelta
    (pairN i j) (pairK i j) hs h₀ ht hd
  choose w hw hb using hm
  have hsum : HasDerivAt (pairModel s)
      (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6, w i j) t := by
    unfold pairModel
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    exact fun j _ => hw i j
  rw [hsum.deriv, pairSlope, pairVariation]
  simp only [← Finset.sum_sub_distrib]
  apply norm_sum_le_of_le
  intro i _
  apply norm_sum_le_of_le
  exact fun j _ => hb i j

#print axioms pair_diff
#print axioms pair_sum

end Karman.Wake
