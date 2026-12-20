import Karman.MeanChain

/-! The four rational comparisons hIncH, hIncJ, hIncD, hIncK of `cylinder_wake`
(incscalar.py:55–94,162,189–198), evaluated in Lean. Each `incRoot` is replaced by its exact value
through `incRoot_of` with the integer square root computed outside and checked here by `norm_num`. -/

namespace Karman.Wake
open Incident

theorem inc_H : (8.58:ℝ)^2 < 3.14159*23.44 ∧ incRoot (11*1.62^2/(4*8.58)) + 0.08 < 1.01 := by
  refine ⟨by norm_num, ?_⟩
  rw [incRoot_of 917144397657122557994727513953460988 (by norm_num) (by norm_num)]
  norm_num

theorem inc_J : 1 < 0.1461^2 * 2 * (23.44:ℝ) ∧
      (1600:ℝ)/6 < (∑ i ∈ Finset.range 30, (5.59:ℝ)^i / i.factorial) ∧
      1.62*0.1461*incRoot (6/80)*(1+incRoot 2/6) +
      1.6*0.1461*incRoot (2/(40*6)) + 2*0.052/23.44 + 4.4*incRoot (1/(40*6))/23.44 +
      0.1461 * incRoot ((1.62*incRoot ((0.25+5.59)/(3.14159*40)))^2 + 0.052^2) +
      0.08 < 0.255 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  · rw [incRoot_of (x := 6/80) 273861278752583056728484891400401066 (by norm_num) (by norm_num),
      incRoot_two,
      incRoot_of (x := 2/(40*6)) 91287092917527685576161630466800355 (by norm_num) (by norm_num),
      incRoot_of (x := 1/(40*6)) 64549722436790281419654423329706660 (by norm_num) (by norm_num),
      incRoot_of (x := (0.25+5.59)/(3.14159*40)) 215576628225640389221642903090575386
        (by norm_num) (by norm_num),
      incRoot_of 353084243422019111710002887398293780 (by norm_num) (by norm_num)]
    norm_num

theorem inc_D : incD*incD4^2 ≤ 0.000071^3 ∧ incD^4*incD4^2 ≤ (1.32e-8)^3 := by
  rw [incD4_eq]
  constructor <;> norm_num [incD]

theorem inc_K : incK < 0.732 := by
  norm_num [incK, incT, incU]

#print axioms inc_H
#print axioms inc_J
#print axioms inc_D
#print axioms inc_K

end Karman.Wake
