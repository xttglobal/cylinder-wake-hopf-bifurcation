import Karman.Statement

/-! # Local integrability of convection and divergence in the exterior domain -/

namespace Karman.Wake
open MeasureTheory

/-- Each velocity component is bounded on compact subsets of the exterior domain,
so multiplying by it preserves local integrability of the weak derivatives. -/
theorem test_conv (v : Jet ℝ) (hv : Derivatives v) (hc : ContinuousOn v.u Ω) (k : Idx) :
    LocallyIntegrableOn (fun x => conv v.u v x k) Ω dx := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have ho : IsOpen Ω := isOpen_lt continuous_const hr
  have h (i : Idx) : LocallyIntegrableOn (fun x => v.u x i * v.d i x k) Ω dx :=
    (hv.1 i k).2.1.continuousOn_mul (continuousOn_pi.mp hc i) ho.isLocallyClosed
  exact (h 0).add (h 1)

/-- The divergence is the sum of two locally integrable weak derivatives. -/
theorem test_div (v : Jet ℝ) (hv : Derivatives v) :
    LocallyIntegrableOn (fun x => v.d 0 x 0 + v.d 1 x 1) Ω dx :=
  (hv.1 0 0).2.1.add (hv.1 1 1).2.1

#print axioms test_conv
#print axioms test_div

end Karman.Wake
