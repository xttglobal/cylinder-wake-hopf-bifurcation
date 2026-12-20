import Karman.ModeMass
import Karman.ModeScale
import Karman.MassRadius

namespace Karman.Wake
open Set

/-- The same mass embedding used in the spectral band identifies the reference
norm, the direct mode norm and the normalization of the dual projection. -/
theorem mode_anchor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : StreamPencil E) (ι : E →ₗ[ℂ] F) (a b : ℂ) (u : E) (k val total : ℝ)
    (hk : 0.186 * 1.00000001 < k)
    (hi : ∀ x, ‖ι x‖ ≤ ‖x‖ / k)
    (hM : ∀ x y, inner ℂ y (A.M x) = (T0 : ℂ) * inner ℂ (ι y) (ι x))
    (hr : 1.803^2 < val - 0.00000001*total ∧ val + 0.00000001*total < 1.804^2)
    (he : |modeNorm A u ^ 2 - val| ≤ 0.00000001*total) :
    modeD A (modeP A a) (modeZ A b) = inner ℂ (ι (modeZ A b)) (ι (modeP A a)) ∧
    modeNorm A (modeP A a) = ‖ι (modeP A a)‖ ∧ (∀ x, ‖ι x‖ ≤ ‖x‖ / 0.186) ∧
    ‖ι u‖ ∈ Ioo 1.803 1.804 := by
  obtain ⟨hd,hp⟩ := mode_mass A ι hM (modeP A a) (modeZ A b)
  rw [(mode_mass A ι hM u u).2] at he
  refine ⟨hd,hp,?_,mass_radius val total _ hr (norm_nonneg _) he⟩
  intro x
  exact (hi x).trans (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
    (le_trans (by norm_num) hk.le))

#print axioms mode_anchor
end Karman.Wake
