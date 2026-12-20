import Karman.SlicePU
import Karman.SlicePV
import Karman.SlicePW
import Karman.IncProfiles

namespace Karman.Wake
open Real MeasureTheory

/-- Uniform scaled transverse L² bounds from the three pointwise bounds on the exterior expansion. -/
theorem inc_transverse (l : ℝ) (hl : 23.44 ≤ l) (u v w : ℝ → ℝ → ℝ)
    (h : ∀ t : ℝ, 1600 ≤ t → ∀ y : ℝ, let r := t+2*y^2/l
                                let g := Real.exp (-(y^2))
                                let b := 1 / √(1+2*y^2)
                                let z := 2*y*√(l*t+y^2)/l
                                |u t z| ≤ 1.94*g/√r+(0.230+3.42*b)/r ∧
                                |v t z| ≤ 0.966*(1+2*y^2)*g/(r*√r)+(0.234+5.18*b)/r^2 ∧
                                |w t z| ≤ 9.4*|y| *g/r+0.234/r^2+33.21*b^2/(r*√r)) :
    (∀ t : ℝ, 1600 ≤ t → √(∫ z : ℝ, (√(√t)*u t z)^2) ≤ 1.62) ∧
    (∀ t : ℝ, 1600 ≤ t → √(∫ z : ℝ, (√(√t)*t*v t z)^2) ≤ 1.6) ∧
    (∀ t : ℝ, 1600 ≤ t → √(∫ z : ℝ, (√(√t)^3*w t z)^2) ≤ 4.4) := by
  have point (t : ℝ) (ht : 1600 ≤ t) :=
    inc_profiles _ _ _ (slice_pu l t hl ht (u t) (v t) (w t) (h t ht))
      (slice_pv l t hl ht (u t) (v t) (w t) (h t ht))
      (slice_pw l t hl ht (u t) (v t) (w t) (h t ht))
  exact ⟨fun t ht => (point t ht).1, fun t ht => (point t ht).2.1, fun t ht => (point t ht).2.2⟩

#print axioms inc_transverse
end Karman.Wake
