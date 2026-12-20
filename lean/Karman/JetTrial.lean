import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-! # Trial norm bounds from coefficient and error estimates -/

namespace Karman.Wake

/-- Upper bound for a trial coefficient in the form used by `checkV`. -/
theorem jet_trial {F : Type} [NormedAddCommGroup F] (v v₀ : F) (V e : ℝ)
    (hv : ‖v₀‖ ≤ 1.00000001 * V) (he : ‖v - v₀‖ ≤ 1.00000001 * e) :
    ‖v‖ ≤ (V + e) * 1.00000001 := by
  linarith only [hv, he, norm_sub_norm_le v v₀]

/-- For the constant coefficient, the quarter-size error bound leaves enough
room for both rounding factors in the lower bound used by `checkBase`. -/
theorem jet_trial_base {F : Type} [NormedAddCommGroup F] (v v₀ : F) (V e : ℝ)
    (hv : V ≤ 1.000000001 * ‖v₀‖) (he : ‖v - v₀‖ ≤ 1.00000001 * e)
    (hs : e ≤ V / 4) : (V - e) / 1.00000001 ≤ ‖v‖ := by
  have ht := norm_sub_norm_le v₀ v
  rw [norm_sub_rev] at ht
  apply (div_le_iff₀ (show (0 : ℝ) < 1.00000001 by linarith only)).mpr
  linarith only [hv, he, hs, ht, norm_nonneg v₀]

#print axioms jet_trial
#print axioms jet_trial_base

end Karman.Wake
