import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- Bound the two coordinates of the inner residual for either mean correction. -/
theorem mean_inner {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U V : X →L[ℝ] ℝ) (x : X) (z : ℂ)
    (hr : ‖U‖ ≤ 2.527) (hi : ‖V‖ ≤ 51.74)
    (he : z = ⟨U x, V x⟩) :
    |z.re| ≤ 2.527 * ‖x‖ ∧ |z.im| ≤ 51.74 * ‖x‖ := by
  subst z
  exact ⟨U.le_of_opNorm_le hr x, V.le_of_opNorm_le hi x⟩

/-- Include the plane field and its correction in the changed mean's inner bound. -/
theorem changed_inner {X : Type} [NormedAddCommGroup X]
    (x a c : X) {E A G : ℝ} (hx : ‖x‖ ≤ E) (hE : E ≤ 0.00259)
    (ha : ‖a‖ ≤ G) (hc : ‖c‖ ≤ G + 16.4*A) (hG : G ≤ 0.00000032) (hA : A ≤ 0.00000025) :
    ‖x + (a - c)‖ ≤ 0.0026 := by
  calc
    ‖x + (a - c)‖ ≤ E + (G + (G + 16.4*A)) :=
      (norm_add_le _ _).trans (add_le_add hx ((norm_sub_le a c).trans (add_le_add ha hc)))
    _ ≤ 0.0026 := by linarith only [hE, hG, hA]

#print axioms mean_inner
#print axioms changed_inner

end Karman.Wake
