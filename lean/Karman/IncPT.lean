import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Karman.Wake

open Real

/-- Pointwise incident bounds after the transverse substitution, with the
square root of the Jacobian absorbed into each profile. -/
theorem inc_pt (l t y u v w : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) :
    let r := t+2*y^2/l
    let j := 2*(l*t+2*y^2)/(l*√(l*t+y^2))
    let x := √(√t)
    let g := Real.exp (-(y^2))
    let b := 1 / √(1+2*y^2)
    let z := 2*y*√(l*t+y^2)/l
    |u| ≤ 1.94*g/√r+(0.230+3.42*b)/r →
    |v| ≤ 0.966*(1+2*y^2)*g/(r*√r)+(0.234+5.18*b)/r^2 →
    |w| ≤ 9.4*|y| * g/r+0.234/r^2+33.21*b^2/(r*√r) →
    |√j*(x*u)| ≤ 1.94*(√j*(x*g/√r))+0.230*(√j*(x/√(t^2+z^2)))+3.42*(√j*(x*b/r)) ∧
    |√j*(x*t*v)| ≤ 0.966*(√j*(x*t*(1+2*y^2)*g/(r*√r)))+
      0.234*(√j*(x*t/(t^2+z^2)))+5.18*(√j*(x*t*b/r^2)) ∧
    |√j*(x^3*w)| ≤ 9.4*(√j*(x^3*|y| * g/r))+0.234*(√j*(x^3/(t^2+z^2)))+
      33.21*(√j*(x^3*b^2/(r*√r))) := by
  intro r j x g b z hu hv hw
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hx : 0 ≤ x := sqrt_nonneg _
  have hr : 0 ≤ r := by unfold r; positivity
  have hrad : t^2 + z^2 = r^2 := by
    unfold z r
    rw [div_pow, mul_pow (2*y), sq_sqrt (by positivity : 0 ≤ l*t+y^2)]
    field_simp
    ring
  have scale (a q M : ℝ) (ha : 0 ≤ a) (hq : |q| ≤ M) :
      |√j*(a*q)| ≤ √j*(a*M) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg j), abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq ha) (sqrt_nonneg j)
  rw [hrad, sqrt_sq hr]
  refine ⟨(scale x u _ hx hu).trans_eq ?_,
    (scale (x*t) v _ (mul_nonneg hx ht0.le) hv).trans_eq ?_,
    (scale (x^3) w _ (pow_nonneg hx _) hw).trans_eq ?_⟩ <;> ring

#print axioms inc_pt

end Karman.Wake
