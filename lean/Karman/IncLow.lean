import Karman.IncJump

namespace Karman.Wake

/-- Round the low-frequency jump estimate upwards and include the omitted modes. -/
theorem inc_low (l D J : ℝ) (hl : 23.44 ≤ l)
    (hd : D = 1 / Real.sqrt (2*l)) (hr : 1 < 0.1461^2 * 2 * (23.44:ℝ))
    (hs : (1600:ℝ)/6 < ∑ i ∈ Finset.range 30, (5.59:ℝ)^i / i.factorial)
    (hj : J ≤ 1.62*D*Real.sqrt (6/80)*(1+Real.sqrt 2/6) +
      1.6*D*Real.sqrt (2/(40*6)) + 2*0.052/l + 4.4*Real.sqrt (1/(40*6))/l +
      D * Real.sqrt (1.62^2 * (0.25+Real.log (1600/6)) / (Real.pi*40) + 0.052^2))
    (hc : 1.62*0.1461*incRoot (6/80)*(1+incRoot 2/6) +
      1.6*0.1461*incRoot (2/(40*6)) + 2*0.052/23.44 + 4.4*incRoot (1/(40*6))/23.44 +
      0.1461 * incRoot ((1.62*incRoot ((0.25+5.59)/(3.14159*40)))^2 + 0.052^2) +
      0.08 < 0.255) : J + 0.08 < 0.255 := by
  obtain ⟨hD, hjump⟩ := inc_jump l D hl hd hr hs
  refine lt_of_le_of_lt ?_ hc
  refine add_le_add (hj.trans (add_le_add ?_ hjump)) le_rfl
  have h₁ : 0 ≤ incRoot (6/80) := (Real.sqrt_nonneg _).trans (sqrt_incRoot _)
  have h₂ : 0 ≤ incRoot (1/(40*6)) := (Real.sqrt_nonneg _).trans (sqrt_incRoot _)
  gcongr <;> exact sqrt_incRoot _

#print axioms inc_low

end Karman.Wake
