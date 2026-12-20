import Karman.GaldiOscillatory
import Karman.H2Add
import Karman.H2Smul
import Mathlib.MeasureTheory.Integral.Prod

/-! # Linear operations on periodic solenoidal forcing -/

namespace Karman.Wake
open MeasureTheory

theorem hforce_zero : Exterior.Htime Ω 0 := by
  refine ⟨fun _ => rfl, MemLp.zero, ae_of_all _ fun _ => ?_, ae_of_all _ fun _ => by simp⟩
  change H₂ (0 : Field ℝ)
  refine ⟨MemLp.zero, fun ε hε => ⟨0, ?_, ?_⟩⟩
  · exact ⟨contDiff_zero_fun, .zero, by simp, fun _ => by simp [partialD]⟩
  · rwa [sub_zero, lpNorm_zero]

theorem hforce_add {f g : ℝ → Field ℝ} (hf : Exterior.Htime Ω f) (hg : Exterior.Htime Ω g) :
    Exterior.Htime Ω (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_, ?_⟩
  · filter_upwards [hf.2.2.1, hg.2.2.1] with t ht hu using h2_add_real ht hu
  · letI : IsFiniteMeasure dτ := by unfold dτ; infer_instance
    letI : SFinite (Exterior.dx Ω) := by unfold Exterior.dx; infer_instance
    have slice (v : ℝ → Field ℝ) (hv : MemLp (joint v) 2 (dτ.prod (Exterior.dx Ω))) :
        ∀ᵐ x ∂(Exterior.dx Ω), Integrable (fun t => v t x) dτ := by
      have hs := (memLp_two_iff_integrable_sq_norm hv.1).mp hv
      filter_upwards [hv.1.prodMk_right, hs.prod_left_ae] with x hm hi
      exact ((memLp_two_iff_integrable_sq_norm hm).mpr hi).integrable one_le_two
    filter_upwards [slice f hf.2.1, slice g hg.2.1, hf.2.2.2, hg.2.2.2] with x hfi hgi hfx hgx
    change (∫ t, f t x + g t x ∂dτ) = 0
    rw [integral_add hfi hgi, hfx, hgx, add_zero]

theorem hforce_smul (r : ℝ) {f : ℝ → Field ℝ} (hf : Exterior.Htime Ω f) :
    Exterior.Htime Ω (r • f) := by
  refine ⟨hf.1.smul r, hf.2.1.const_smul r, ?_, ?_⟩
  · filter_upwards [hf.2.2.1] with t ht using h2_smul_real r ht
  · filter_upwards [hf.2.2.2] with x hx
    change (∫ t, r • f t x ∂dτ) = 0
    rw [integral_smul, hx, smul_zero]

#print axioms hforce_zero
#print axioms hforce_add
#print axioms hforce_smul

end Karman.Wake
