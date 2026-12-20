import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Strouhal number and period along a frequency branch. -/

open Real

namespace Karman.Wake

/-- Right derivative of the Strouhal number in the rescaled parameter `r = 2 * l`. -/
theorem strouhal_deriv {W : ℝ → ℝ} {l b : ℝ} (hl : 0 < l) (hW : HasDerivAt W b l) :
    HasDerivWithinAt (fun r => W (r / 2) / (π * (r / 2)))
      ((b - W l / l) / (2 * π * l)) (Set.Ici (2 * l)) (2 * l) := by
  have hq := hW.fun_div (hasDerivAt_const_mul (x := l) π) (mul_pos pi_pos hl).ne'
  have hs := (hasDerivAt_id' (2 * l)).div_const 2
  rw [show (b - W l / l) / (2 * π * l) =
      (b * (π * l) - W l * π) / (π * l) ^ 2 * (1 / 2) by
    field_simp [pi_ne_zero]]
  exact (hq.comp_of_eq _ hs (by ring)).hasDerivWithinAt

/-- A strictly increasing frequency positive at the left endpoint gives a decreasing period. -/
theorem period_decreases {W : ℝ → ℝ} {l d : ℝ} (hw : 0 < W l)
    (h : StrictMonoOn W (Set.Icc l (l + d))) :
    StrictAntiOn (fun r => 2 * π / W r) (Set.Icc l (l + d)) := by
  intro x hx y hy hxy
  have hl : l ∈ Set.Icc l (l + d) := ⟨le_rfl, hx.1.trans hx.2⟩
  have hpos := hw.trans_le (h.monotoneOn hl hx hx.1)
  exact div_lt_div_of_pos_left (mul_pos zero_lt_two pi_pos) hpos (h hx hy hxy)

#print axioms strouhal_deriv
#print axioms period_decreases

end Karman.Wake
