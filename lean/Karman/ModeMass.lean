import Karman.Localization
import Karman.StreamPencil

namespace Karman.Wake

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Mass pairing in stream coordinates with the pencil scale removed. -/
noncomputable def modeD (A : StreamPencil E) (v z : E) :=
  inner ℂ z (A.M v) / (T0 : ℂ)

/-- Size of a mode measured by the diagonal mass pairing. -/
noncomputable def modeNorm (A : StreamPencil E) (v : E) :=
  Real.sqrt (modeD A v v).re

/-- The mass representation identifies both stream quantities with their
counterparts in the velocity space. -/
theorem mode_mass {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : StreamPencil E) (ι : E →ₗ[ℂ] F)
    (hM : ∀ x y, inner ℂ y (A.M x) = (T0 : ℂ) * inner ℂ (ι y) (ι x)) (v z : E) :
    modeD A v z = inner ℂ (ι z) (ι v) ∧ modeNorm A v = ‖ι v‖ := by
  have hT : 0 < T0 := by
    rw [T0, Rat.cast_pos]
    decide +kernel
  have hd (y : E) : modeD A v y = inner ℂ (ι y) (ι v) := by
    rw [modeD, hM, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hT.ne')]
  refine ⟨hd z, ?_⟩
  rw [modeNorm, hd]
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) (ι v)).symm

#print axioms mode_mass

end Karman.Wake
