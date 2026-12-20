import Karman.StreamPencil
import Karman.JetRoot

/-! # Rescaling the primal and dual modes at the selected root -/

namespace Karman.Wake

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def modeP (A : StreamPencil E) (a : ℂ) := a • A.primal (selected A.scalar)

noncomputable def modeZ (A : StreamPencil E) (a : ℂ) := a • A.dual (star (selected A.scalar))

theorem mode_scale (A : StreamPencil E) (a b : ℂ)
    (h : A.op (selected A.scalar) (A.primal (selected A.scalar)) = 0 ∧
      ∀ v, inner ℂ (A.dual (star (selected A.scalar))) (A.op (selected A.scalar) v) = 0) :
    A.op (selected A.scalar) (modeP A a) = 0 ∧
    ∀ v, inner ℂ (modeZ A b) (A.op (selected A.scalar) v) = 0 := by
  constructor
  · rw [modeP, map_smul, h.1, smul_zero]
  · intro v
    rw [modeZ, inner_smul_left, h.2 v, mul_zero]

#print axioms mode_scale

end Karman.Wake
