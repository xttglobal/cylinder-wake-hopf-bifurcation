import Karman.TestConv
import Karman.TestAE
import Karman.TestIncompressible
import Karman.TestResidual

namespace Karman.Wake
open MeasureTheory
open scoped ContDiff

/-- Vanishing against gradients of smooth exterior tests implies zero divergence a.e. -/
theorem test_sol (v : Jet ℝ) (hv : Derivatives v)
    (h : ∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, partialD 0 φ x * v.u x 0 ∂dx) + (∫ x, partialD 1 φ x * v.u x 1 ∂dx) = 0) :
    Solenoidal v := by
  apply test_ae (fun x => v.d 0 x 0 + v.d 1 x 1) (test_div v hv)
  intro φ hd hs hu
  refine test_incompressible v hv φ hd hs hu ?_ (h φ hd hs hu)
  intro i
  exact test_integrable (fun x => v.d i x i) φ (hv.1 i i).2.1 hd.continuous hs hu

#print axioms test_sol

end Karman.Wake
