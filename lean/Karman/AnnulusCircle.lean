import Karman.AnnulusIneq

/-!
# The circle form of the radial lemma (slot sw2)

For φ Lipschitz with φ = 0 on r = 1 and a measurable weight w ≥ 0, on D = {1 < r < R}:
∫_D |φ| w ≤ (∫_D |∇φ|²)^{1/2} · ∫_1^R r √(log r) (∫_{-π}^{π} w(r,θ)² dθ)^{1/2} dr.
Hölder on each circle, then `radial_bound` (|φ(r,θ)|² ≤ log r · Q(θ)) integrated in θ (`lintegral_Q`), and
E_r ≤ E (`E_split`). This is the inequality the sw2 route of `moving-weights-spec.md` uses, with w = D_Z|U|.
-/

noncomputable section
namespace Karman.Wake
namespace Annulus
open MeasureTheory Set Filter Real
open scoped Topology NNReal ENNReal

variable {φ : Point → Idx → ℝ} {K : ℝ≥0}

theorem circle_l1 (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0) {R : ℝ}
    {w : Point → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x in annulus R, ENNReal.ofReal (nrm φ x) * w x ≤
      (∫⁻ x in annulus R, ENNReal.ofReal (gradSq φ x)) ^ (1 / 2 : ℝ) *
        ∫⁻ r in Ioo 1 R, ENNReal.ofReal r * (ENNReal.ofReal (√(log r)) *
          (∫⁻ θ in Ioo (-π) π, w (pol r θ) ^ 2) ^ (1 / 2 : ℝ)) := by
  set E := ∫⁻ x in annulus R, ENNReal.ofReal (gradSq φ x) with hEdef
  have hErE : Er φ R ≤ E := by rw [hEdef, E_split R]; exact le_self_add
  have hnrm : Continuous (nrm φ) := (nrm_lip hφ).continuous
  have hf : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (nrm φ (pol p.1 p.2)) * w (pol p.1 p.2)) :=
    ((hnrm.comp continuous_pol).measurable.ennreal_ofReal).mul (hw.comp continuous_pol.measurable)
  rw [lintegral_annulus, ← lintegral_r_mul_circ R hf,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (E_ne_top hφ R))]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [mul_left_comm]
  refine mul_le_mul_left' ?_ _
  have hray : Continuous (fun θ : ℝ => pol r θ) :=
    continuous_pol.comp (Continuous.prodMk continuous_const continuous_id)
  have hA : AEMeasurable (fun θ => ENNReal.ofReal (nrm φ (pol r θ))) (volume.restrict (Ioo (-π) π)) :=
    (hnrm.comp hray).measurable.ennreal_ofReal.aemeasurable
  have hB : AEMeasurable (fun θ => w (pol r θ)) (volume.restrict (Ioo (-π) π)) :=
    (hw.comp hray.measurable).aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (-π) π))
    Real.HolderConjugate.two_two hA hB
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hH
  have hrad : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (nrm φ (pol r θ)) ^ 2 ≤ ENNReal.ofReal (log r) * E := by
    calc ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (nrm φ (pol r θ)) ^ 2
        ≤ ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (log r) * Q φ R θ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (ae_ray hφ), ae_restrict_mem measurableSet_Ioo] with θ hθ hθI
          rw [← ENNReal.ofReal_pow (nrm_nonneg _), nrm_sq]
          exact radial_bound hφ h1 hr (hθ hθI)
      _ = ENNReal.ofReal (log r) * Er φ R := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Q]
      _ ≤ ENNReal.ofReal (log r) * E := mul_le_mul_left' hErE _
  calc ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (nrm φ (pol (r, θ).1 (r, θ).2)) * w (pol (r, θ).1 (r, θ).2)
      = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (nrm φ (pol r θ)) * w (pol r θ) := rfl
    _ ≤ (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (nrm φ (pol r θ)) ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ θ in Ioo (-π) π, w (pol r θ) ^ 2) ^ (1 / 2 : ℝ) := hH
    _ ≤ (ENNReal.ofReal (log r) * E) ^ (1 / 2 : ℝ) *
          (∫⁻ θ in Ioo (-π) π, w (pol r θ) ^ 2) ^ (1 / 2 : ℝ) :=
        mul_le_mul_right' (ENNReal.rpow_le_rpow hrad (by norm_num)) _
    _ = E ^ (1 / 2 : ℝ) * (ENNReal.ofReal (√(log r)) *
          (∫⁻ θ in Ioo (-π) π, w (pol r θ) ^ 2) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (log_nonneg hr.1.le) (by norm_num)]
        ring

#print axioms circle_l1

end Annulus
end Karman.Wake
