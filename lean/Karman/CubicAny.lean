import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The projected cubic coefficient is independent of the choice of forced response. -/

namespace Karman.Wake

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The mean and second harmonic responses can be chosen in the full space
when the projected product vanishes on the kernel of `T`. -/
theorem cubic_any
    (T : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y) (π : Y →L[ℝ] ℂ) (l : ℝ)
    (v : X) (a h : X) (fa fh : Y) (A B C H D : ℂ)
    (hf : -(l • N v v) = fa + fh) (ha : T a = fa) (hh : T h = fh)
    (hm : π (N a v + N v a) = (A + B + C) / D)
    (hs : π (N h v + N v h) = H / D)
    (hker : ∀ r : X, T r = 0 → π (N r v + N v r) = 0) :
    ∀ r : X, T r = -(l • N v v) →
      (l : ℂ) * (A + B + C + H) / D = l • π (N r v + N v r) := by
  intro r hr
  have hzero := hker (r - (a + h)) (by rw [map_sub, map_add, hr, ha, hh, hf, sub_self])
  let F := π.comp (N.flip v + N v)
  change F (r - (a + h)) = 0 at hzero
  rw [map_sub, sub_eq_zero] at hzero
  change F a = _ at hm
  change F h = _ at hs
  change _ = l • F r
  rw [hzero, map_add, hm, hs, Complex.real_smul, mul_div_assoc, add_div]

#print axioms cubic_any

end Karman.Wake
