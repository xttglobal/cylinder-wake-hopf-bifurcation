import Karman.StreamPencil

namespace Karman.Wake

open ContinuousLinearMap (adjoint)
open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Translate the scalar pencil to the origin, conjugating the test coordinate. -/
theorem stream_translate (A : StreamPencil E) (t : ℂ) :
    (fun s => A.scalar (t + s)) =ᶠ[𝓝 (0 : ℂ)] fun s =>
      innerSL ℂ (A.dual (star t + star s))
        (A.op t (A.primal (t + s)) + s • A.M (A.primal (t + s))) := by
  refine Eventually.of_forall fun s => ?_
  have hop : A.op (t + s) = A.op t + s • A.M := by
    simp only [StreamPencil.op, add_smul, add_assoc]
  simp only [StreamPencil.scalar, star_add, hop, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply]

/-- The local correction equations give the projected equations for the
translated trials of the original pencil and its adjoint. -/
theorem stream_near_translate (A : StreamPencil E) (t : ℂ)
    (hp : ∀ᶠ s in 𝓝 (0 : ℂ),
      inner ℂ A.u (A.U (t + s) - corrected (A.op t + s • A.M) A.u A.z (A.U (t + s))) = 0 ∧
      ∃ c : ℂ, (A.op t + s • A.M)
        (corrected (A.op t + s • A.M) A.u A.z (A.U (t + s))) = c • A.z)
    (hq : ∀ᶠ s in 𝓝 (0 : ℂ),
      inner ℂ A.z (A.Z (star t + s) -
        corrected (adjoint (A.op t) + s • adjoint A.M) A.z A.u (A.Z (star t + s))) = 0 ∧
      ∃ c : ℂ, (adjoint (A.op t) + s • adjoint A.M)
        (corrected (adjoint (A.op t) + s • adjoint A.M) A.z A.u (A.Z (star t + s))) = c • A.u) :
    (∀ᶠ s in 𝓝 (0 : ℂ), inner ℂ A.u (A.U (t + s) - A.primal (t + s)) = 0 ∧
      ∃ c : ℂ, (A.op t + s • A.M) (A.primal (t + s)) = c • A.z) ∧
    (∀ᶠ s in 𝓝 (0 : ℂ), inner ℂ A.z (A.Z (star t + s) - A.dual (star t + s)) = 0 ∧
      ∃ c : ℂ, (adjoint (A.op t) + s • adjoint A.M) (A.dual (star t + s)) = c • A.u) := by
  constructor
  · simpa only [StreamPencil.primal, StreamPencil.op, add_smul, add_assoc] using hp
  · simpa only [StreamPencil.dual, StreamPencil.op, map_add, map_smulₛₗ,
      starRingEnd_apply, add_smul, add_assoc] using hq

#print axioms stream_translate
#print axioms stream_near_translate

end Karman.Wake
