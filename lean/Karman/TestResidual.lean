import Karman.Statement

/-! Local integrability of the steady residual and its pairing with a test function. -/

namespace Karman.Wake
open MeasureTheory

/-- The weak derivatives supply every linear term of the steady residual. -/
theorem test_residual (s : Flow) (q l : ℝ) (hv : Derivatives s.vel) (hp : D1 q s.pr)
    (k : Idx) (hc : LocallyIntegrableOn (fun x => conv s.vel.u s.vel x k) Ω dx) :
    LocallyIntegrableOn (fun x => lap s.vel x k +
      l * (s.vel.d 0 x k - conv s.vel.u s.vel x k) - s.pr.grad x k) Ω dx := by
  have hΔ := (hv.2 0 0 k).2.1.add (hv.2 1 1 k).2.1
  have hd := ((hv.1 0 k).2.1.sub hc).smul l
  exact (hΔ.add hd).sub (hp.1 k).2.1

/-- A compactly supported continuous test in the exterior localizes the integral. -/
theorem test_integrable (f φ : Point → ℝ) (hf : LocallyIntegrableOn f Ω dx)
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (hu : tsupport φ ⊆ Ω) :
    Integrable (fun x => φ x * f x) dx := by
  have hi := hf.integrableOn_compact_subset hu hs
  apply (hi.continuousOn_mul hφ.continuousOn hs).integrable_of_forall_notMem_eq_zero
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

#print axioms test_residual
#print axioms test_integrable

end Karman.Wake
