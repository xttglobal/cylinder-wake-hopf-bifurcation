import Karman.CanonCandidate

/-! The stream pencil, its two polynomial trials and the scalar reduction.
These are data only. Invertibility and every estimate are proved or supplied separately. -/

noncomputable section
namespace Karman.Wake
open ContinuousLinearMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The corrected vector: among the vectors `x` with the trial's first coordinate
(`⟪u, U - x⟫ = 0`) that are sent into the test line (`L x ∈ ℂ z`), the least-norm one, i.e. the
unique one orthogonal to every difference of two such vectors (`Sector.canon`). A fallback
(`U`) gives a total function where no such least-norm vector exists (in a complete space: where
the condition is unsolvable). -/
def corrected (L : E →L[ℂ] E) (u z U : E) : E := Sector.canon L u z U

/-- Unrestricted input data at a fixed value of the flow parameter.
The argument of the adjoint trial is the conjugate spectral coordinate. -/
structure StreamPencil (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  L : E →L[ℂ] E
  M : E →L[ℂ] E
  u : E
  z : E
  U : ℂ → E
  Z : ℂ → E

namespace StreamPencil
variable (A : StreamPencil E)

def op (t : ℂ) := A.L + t • A.M

def primal (t : ℂ) := corrected (A.op t) A.u A.z (A.U t)

variable [CompleteSpace E]

def dual (s : ℂ) :=
  corrected (adjoint A.L + s • adjoint A.M) A.z A.u (A.Z s)

/-- Pair the pencil on the two corrected trials. SchurIdentity proves
equality with the scalar in the paper wherever the projected equations hold. -/
def scalar (t : ℂ) := inner ℂ (A.dual (star t)) (A.op t (A.primal t))

end StreamPencil
end Karman.Wake
