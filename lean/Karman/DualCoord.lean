import Karman.MeanInner

namespace Karman.Wake

/-- Bound each coordinate of the dual residual using a common bound on the input. -/
theorem dual_coord {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (U V : X →L[ℝ] ℝ) (z : ℂ) (u v b : ℝ)
    (h : z = ⟨U x, V x⟩) (hu : ‖U‖ ≤ u) (hv : ‖V‖ ≤ v) (hx : ‖x‖ ≤ b) :
    |z.re| ≤ u*b ∧ |z.im| ≤ v*b := by
  subst z
  exact ⟨U.le_of_opNorm_le_of_le hu hx, V.le_of_opNorm_le_of_le hv hx⟩

#print axioms dual_coord

end Karman.Wake
