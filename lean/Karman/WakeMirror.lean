import Karman.BaseSymmetry

/-! # Reflection projection of a wake correction -/

namespace Karman.Wake
open MeasureTheory

/-- Average the longitudinal component with its reflection and take the odd
part of the transverse component. -/
noncomputable def mirrorCorrection (g : Field ℝ) : Field ℝ := fun x i =>
  if i = 0 then (g x 0 + g (x.1, -x.2) 0) / 2
  else (g x 1 - g (x.1, -x.2) 1) / 2

/-- Reconstruct the velocity from the projected correction. The pressure and
derivative fields are supplied by `s` and remain unchanged. -/
noncomputable def mirrorFlow (l : ℝ) (s : Flow) : Flow :=
  let u : Field ℝ := fun y => -baseFlow l (-y) - mirrorCorrection (correction l s.vel) (-y)
  { s with vel := { s.vel with u := u } }

theorem correction_mirrorFlow (l : ℝ) (s : Flow) :
    correction l (mirrorFlow l s).vel = mirrorCorrection (correction l s.vel) := by
  funext x
  change -(-baseFlow l (- -x) - mirrorCorrection (correction l s.vel) (- -x)) -
    baseFlow l x = _
  rw [neg_neg, neg_sub, sub_neg_eq_add, add_sub_cancel_right]

theorem mirror_symmetric (l : ℝ) (s : Flow) : Symmetric (mirrorFlow l s).vel := by
  refine wake_symmetry l _ (ae_of_all _ fun x => ?_)
  rw [correction_mirrorFlow]
  have h (g : Field ℝ) (y : Point) :
      mirrorCorrection g (y.1, -y.2) 0 = mirrorCorrection g y 0 ∧
      mirrorCorrection g (y.1, -y.2) 1 = -mirrorCorrection g y 1 := by
    simp [mirrorCorrection, add_comm, ← neg_div, neg_sub]
  exact h (correction l s.vel) (-x)

#print axioms correction_mirrorFlow
#print axioms mirror_symmetric

end Karman.Wake
