import Karman.IncGrad

namespace Karman.Wake

/-- The incident velocity and gradient bounds control the plane energy norm. -/
theorem plane_energy (w U V : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h : w^2 ≤ V^2 + 0.186^2*U^2)
    (hU : U < 2.5e-7) (hV : V < 3.2e-7) : w ≤ 0.0000004 := by
  refine le_of_sq_le_sq (h.trans ?_) (by norm_num)
  calc
    V^2 + 0.186^2*U^2 ≤ (3.2e-7)^2 + 0.186^2*(2.5e-7)^2 :=
      add_le_add (pow_le_pow_left₀ hv hV.le 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hU.le 2) (sq_nonneg _))
    _ ≤ 0.0000004^2 := by norm_num

#print axioms plane_energy

end Karman.Wake
