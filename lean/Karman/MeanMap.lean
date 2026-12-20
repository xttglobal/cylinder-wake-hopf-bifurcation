import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- The coupled bounds for the two mean errors, with the same linear
part for the fixed and changed means. -/
noncomputable def meanMap (m ma ρ rw oc n E M : ℝ) : ℝ × ℝ :=
  let c : ℝ := 1 / (1 - 0.77 * (1 + 0.000142))
  let P := M + m
  let A := c * (ma + 0.000142 * M)
  let B := 0.00169 * P + 0.06252 * A + ρ +
    2 * 23.49 * 1.631^2 * 1600 * 0.0000000042 * (E+n)
  (2*B + 0.00085*P + 0.02842*A,
    c*(24.25*B + 0.03*P + 0.9*A + 0.77*ma + 0.18*rw + oc +
      2 * 23.49 * 1.631 * 40 * 805.6 * 0.0000000042 * (E+n)))

/-- A strict upper solution bounds every pair satisfying both error
inequalities. Subtracting the two evaluations cancels all source terms. -/
theorem mean_map {m ma ρ rw oc n E M x y : ℝ} (he : 0 < x) (hm : 0 < y)
    (h₁ : (meanMap m ma ρ rw oc n x y).1 < x) (h₂ : (meanMap m ma ρ rw oc n x y).2 < y)
    (hE : E ≤ (meanMap m ma ρ rw oc n E M).1) (hM : M ≤ (meanMap m ma ρ rw oc n E M).2) :
    E ≤ x ∧ M ≤ y := by
  clear he hm
  have dE := sub_le_sub hE h₁.le
  have dM := sub_le_sub hM h₂.le
  norm_num [meanMap] at dE dM
  constructor <;> linarith only [dE, dM]

#print axioms mean_map

end Karman.Wake
