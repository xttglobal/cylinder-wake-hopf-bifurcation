import Karman.IncJacDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Change of variables for the transverse integral in the downstream wake. -/

namespace Karman.Wake

open Real MeasureTheory

/-- The transverse substitution covers the whole real line with positive Jacobian. -/
theorem inc_sub (l t : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) (f : ℝ → ℝ) :
    (∫ z : ℝ, f z) = (∫ y : ℝ, 2*(l*t+2*y^2)/(l*√(l*t+y^2)) * f (2*y*√(l*t+y^2)/l)) := by
  have hl₀ : 0 < l := by linarith
  have ht₀ : 0 < t := by linarith
  have hj (y : ℝ) : |2*(l*t+2*y^2)/(l*√(l*t+y^2))| = 2*(l*t+2*y^2)/(l*√(l*t+y^2)) :=
    abs_of_pos (by positivity)
  have hb := inc_jac_map l t hl ht
  simpa only [Set.image_univ_of_surjective hb.2, Measure.restrict_univ, hj, smul_eq_mul] using
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ => (inc_jac_deriv l t y hl ht).hasDerivWithinAt) hb.1.injOn f

/-- Squared distance from the origin after the transverse substitution. -/
theorem inc_radius (l t y : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) :
    t^2+(2*y*√(l*t+y^2)/l)^2 = (t+2*y^2/l)^2 := by
  have hl₀ : 0 < l := by linarith
  have ht₀ : 0 < t := by linarith
  rw [div_pow, mul_pow (2*y), Real.sq_sqrt (by positivity : 0 ≤ l*t+y^2)]
  field_simp
  ring

#print axioms inc_sub
#print axioms inc_radius

end Karman.Wake
