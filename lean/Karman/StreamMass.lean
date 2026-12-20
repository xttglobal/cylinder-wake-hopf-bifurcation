import Karman.StreamNorm
import Karman.MassMap

/-! # The L² pairing of stream fields in log-polar variables (for `hMass`)

⟪ι v₁, ι v₂⟫ = ½ ∫_{half strip} conj Ψ₁_ξ Ψ₂_ξ + conj Ψ₁_θ Ψ₂_θ for the stream fields v of two `StreamHyp` streams.
With `pencilAt_modeNorm` (the mode norm of the concrete pencil is ‖ι v‖), `hMass` asks for an enclosure of
½ ∫_{half strip} |Ψ_ξ|² + |Ψ_θ|² of the compressed reference stream. Same route as `inner_streamField_halfStrip`
(change of variables without integrability hypotheses, pointwise velocity pairing on the half strip).
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Set
open scoped ComplexConjugate

/-- The integrand of the L² pairing in log-polar variables. -/
def massDensity (Ψ₁ Ψ₂ : ℂ → ℂ) (w : ℂ) : ℂ :=
  conj (dξ Ψ₁ w) * dξ Ψ₂ w + conj (dθ Ψ₁ w) * dθ Ψ₂ w

theorem inner_ι_streamField {Ψ₁ Ψ₂ : ℂ → ℂ} {c₁ c₂ : ℂ} {ξ₁ ξ₂ : ℝ}
    (h₁ : StreamHyp Ψ₁ c₁ ξ₁) (h₂ : StreamHyp Ψ₂ c₂ ξ₂) (κ : ℝ) [Fact (0 < κ)] :
    inner ℂ (VK.ι κ (VK.toVκ κ (streamField Ψ₁ c₁ ξ₁ h₁ κ)))
        (VK.ι κ (VK.toVκ κ (streamField Ψ₂ c₂ ξ₂ h₂ κ))) =
      (1 / 2 : ℂ) * ∫ w in halfStrip, massDensity Ψ₁ Ψ₂ w := by
  rw [VK.ι_toVκ, VK.ι_toVκ, VK.ι₀_apply, VK.ι₀_apply, VK.inner_ι₀ₗ, streamField_val,
    streamField_val, integral_dx_eq_halfStrip, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_halfStrip fun w hw => ?_
  have hx : Complex.exp w = toC (toC.symm (Complex.exp w)) := (toC.apply_symm_apply _).symm
  have hz : toC (toC.symm (Complex.exp w)) ≠ 0 := by
    rw [toC.apply_symm_apply]; exact Complex.exp_ne_zero w
  rw [vel_pair h₁ h₂ _ hz hx, toC.apply_symm_apply, conj_inv_sqrt_two_mul, Complex.real_smul,
    massDensity]
  have hn : (Complex.normSq (Complex.exp w) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Complex.normSq_pos.2 (Complex.exp_ne_zero w)).ne'
  field_simp

/-- The squared L² norm of a stream field. -/
theorem norm_ι_streamField_sq {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) (κ : ℝ)
    [Fact (0 < κ)] :
    ((‖VK.ι κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ))‖ ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∫ w in halfStrip, massDensity Ψ Ψ w := by
  rw [← inner_ι_streamField h h κ, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Control that must fail: the mass identity without the ½ is false for the control stream. -/
theorem ctrl_mass_ne_strip (κ : ℝ) [Fact (0 < κ)] :
    inner ℂ (VK.ι κ (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ)))
        (VK.ι κ (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ))) ≠
      ∫ w in halfStrip, massDensity ctrlStream ctrlStream w := by
  intro hbad
  have hgood := inner_ι_streamField ctrl_streamHyp ctrl_streamHyp κ
  have h0 : inner ℂ (VK.ι κ (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ)))
      (VK.ι κ (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ))) = 0 := by
    rw [hgood] at hbad ⊢
    linear_combination (-1 : ℂ) * hbad
  rw [inner_self_eq_zero, VK.ι_toVκ, VK.ι₀_apply] at h0
  exact ctrl_streamField_ne_zero κ (VK.ι₀ₗ_eq_zero κ h0)

end Karman.Wake

#print axioms Karman.Wake.inner_ι_streamField
#print axioms Karman.Wake.norm_ι_streamField_sq
#print axioms Karman.Wake.ctrl_mass_ne_strip
