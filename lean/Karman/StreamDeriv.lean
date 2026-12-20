import Karman.StreamBlock
import Karman.BlockRoot

namespace Karman.Wake

/-- At a common primal and dual root, the derivative of the reduced scalar
is the pairing of the corrected trials through the mass operator. -/
theorem stream_deriv {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : StreamPencil E) (t : ℂ)
    (hp : DifferentiableAt ℂ (fun x => A.primal (t+x)) 0)
    (hq : DifferentiableAt ℂ (fun x => innerSL ℂ (A.dual (star t + star x))) 0)
    (hr : A.op t (A.primal t) = 0)
    (hl : ∀ v, inner ℂ (A.dual (star t)) (A.op t v) = 0) :
    deriv A.scalar t = inner ℂ (A.dual (star t)) (A.M (A.primal t)) := by
  have h := scalar_deriv_moving (A.op t) A.M (fun x => A.primal (t+x))
    (fun x => innerSL ℂ (A.dual (star t + star x))) hp hq
    (by simpa only [add_zero] using hr)
    (by simpa only [star_zero, add_zero, innerSL_apply_apply] using hl)
  simpa only [deriv_comp_const_add, add_zero, star_zero, innerSL_apply_apply] using
    (h.congr_of_eventuallyEq (stream_translate A t)).deriv

#print axioms stream_deriv

end Karman.Wake
