import Karman.BaseRemBound
import Karman.MoveWeights34
import Karman.RemAssembly

/-!
# `BaseRem` from two (b) premises

`notes/lean/baserem-plan.md`, step 5. `BaseRem TA` follows from `BaseExtraCertified` (the base program's bound on
the change beyond the linear term, ledger S4) and `MoveWeights34Certified TA` (jet.py W[3], W[4]):
C = 𝒯_ℂ(β′_z) (`baseRem_op`), ‖β′_z‖₂ ≤ nonlinear S/(√2 λ_c) on the trial supports (the Schwarz gain with the
headroom √2·.0000143496 < .000025), and the Euclidean complex slots `slotE_sw4/sw3/adj` (factor √2: the sharp
pointwise constant for a complex field bounded in the Euclidean norm, `notes/lean/transport-cx-done.md`).
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open JetData

lemma sqrt_two_lt : Real.sqrt 2 < 1.4143 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The pointwise bound with the √2 headroom. -/
theorem betaM_bound2 (hBX : BaseExtraCertified) {S : ℝ} (hS1 : S ≤ 0.6251) {z : ℂ}
    (hz : ‖(z - (LC : ℂ)) / (H0 : ℂ)‖ ≤ S) :
    ∀ᵐ x ∂(volume : Measure Point), x ∈ Ω → radius x < Real.exp TrialStream.ξL →
      ‖betaM z x 0‖ ^ 2 + ‖betaM z x 1‖ ^ 2 ≤ (nonlinear S / (Real.sqrt 2 * LC)) ^ 2 := by
  have hH0 : (0 : ℝ) < H0 := by norm_num [H0]
  have hLC := LC_pos'
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hnH : ‖(H0 : ℂ)‖ = H0 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH0]
  have hzS : ‖z - (LC : ℂ)‖ ≤ S * H0 := by
    rw [norm_div, hnH, div_le_iff₀ hH0] at hz; exact hz
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hz
  have hzb : z ∈ closedBall (LC : ℂ) 0.04 := by
    rw [mem_closedBall, dist_eq_norm]
    refine hzS.trans ?_
    have : S * H0 ≤ 0.6251 * H0 := mul_le_mul_of_nonneg_right hS1 hH0.le
    refine this.trans ?_
    norm_num [H0]
  filter_upwards [baseExtra_gain hBX, betaM_ae z] with x hx he hΩ hr
  have h1 := hx hΩ hr z hzb
  rw [← he] at h1
  have hq : (‖z - (LC : ℂ)‖ / 0.04) ^ 2 ≤ (S * H0 / 0.04) ^ 2 := by
    have := div_le_div_of_nonneg_right hzS (by norm_num : (0 : ℝ) ≤ 0.04)
    exact pow_le_pow_left₀ (by positivity) this 2
  have hc : Real.sqrt 2 * 0.0000143496 ≤ 0.000025 := by
    nlinarith [sqrt_two_lt]
  have h2 : Real.sqrt 2 * (LC * vnorm (betaM z x)) ≤ nonlinear S := by
    have h1' := mul_le_mul_of_nonneg_left h1 hs2.le
    refine h1'.trans ?_
    unfold nonlinear
    calc Real.sqrt 2 * (0.0000143496 * (‖z - (LC : ℂ)‖ / 0.04) ^ 2)
        = (Real.sqrt 2 * 0.0000143496) * (‖z - (LC : ℂ)‖ / 0.04) ^ 2 := by ring
      _ ≤ 0.000025 * (S * H0 / 0.04) ^ 2 := mul_le_mul hc hq (by positivity) (by norm_num)
  have h3 : vnorm (betaM z x) ≤ nonlinear S / (Real.sqrt 2 * LC) := by
    rw [le_div_iff₀ (by positivity)]
    calc vnorm (betaM z x) * (Real.sqrt 2 * LC) = Real.sqrt 2 * (LC * vnorm (betaM z x)) := by ring
      _ ≤ nonlinear S := h2
  rw [← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nonneg _) h3 2

lemma essBC_betaM {z : ℂ} (hz : z ∈ ball (LC : ℂ) 1) : EssBC (betaM z) := by
  have edC : EssBC fdC := essBC_ofReal measurable_dLC dLC_le
  have := essBC_add (essBC_add (essBC_baseFlowC hz) (essBC_smul (-1) (essBC_baseFlowC LC_mem_ball)))
    (essBC_smul (-(z - LC)) edC)
  convert this using 1; funext x k; simp only [betaM, fdC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **`BaseRem` from `BaseExtraCertified` and `MoveWeights34Certified`.** -/
theorem baseRem_of (TA : TrialData.TrialArchive) (hBX : BaseExtraCertified)
    (h34 : MoveW.MoveWeights34Certified TA) : BaseRem TA := by
  intro l hl z hz S hs hS t ht
  dsimp only
  have hLC := LC_pos'
  have hl0 : 0 < l := by linarith [hl.1]
  have hlb : (l : ℂ) ∈ ball (LC : ℂ) 1 := by
    have : l ∈ ball LC 1 := by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> norm_num [LC] <;> linarith [hl.1, hl.2]
    exact ofReal_mem_ball this
  have hzb : z ∈ ball (LC : ℂ) 1 := by
    have h1 : dist z (l : ℂ) < 0.0141 := hz
    have h2 : dist (l : ℂ) (LC : ℂ) < 0.0043 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> norm_num [LC] <;> linarith [hl.1, hl.2]
    rw [mem_ball]; linarith [dist_triangle z (l : ℂ) (LC : ℂ)]
  rw [baseRem_op hl0 hlb hzb]
  set s : ℂ := (z - (LC : ℂ)) / (H0 : ℂ) with hsdef
  set β := betaM z
  set M : ℝ := nonlinear S / (Real.sqrt 2 * LC) with hMdef
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hM0 : 0 ≤ M := div_nonneg (nonlinear_nonneg S) (by positivity)
  have hLM : LC * (Real.sqrt 2 * M) = nonlinear S := by
    rw [hMdef]; field_simp
  have hβ : EssBC β := essBC_betaM hzb
  have hβM := betaM_bound2 hBX hS hs
  have hs1 : ‖s‖ ≤ 1 := hs.trans (hS.trans (by norm_num))
  have haU : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1 := fun j => norm_monoC_le_one hs1 ht j
  have haZ : ∀ j : Fin 6, ‖monoC (star s) (star t) j‖ ≤ 1 :=
    fun j => norm_monoC_le_one (by rwa [norm_star]) (by rwa [norm_star]) j
  set U := VK.trialU (trialV TA) s t
  set Z := VK.trialZ (trialV TA) s (star t)
  set T := transOpCAE β
  have hnLC : ‖(LC : ℂ)‖ = LC := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  have w4 : 0 ≤ chainSw 4 := weight_nonneg (i := 4) (by norm_num)
  have s4 := MoveW.slotE_sw4 TA h34.1 hβ hM0 hβM s t haU
  have s3 := MoveW.slotE_sw3 TA h34.2 hβ hM0 hβM s (star t) t haZ haU
  have sa := MoveW.slotE_adj TA hβ hM0 hβM s (star t)
  have hsM : 0 ≤ Real.sqrt 2 * M := mul_nonneg hs2.le hM0
  have n4 : ‖T U‖ ≤ chainSw 4 * (Real.sqrt 2 * M) :=
    MoveW.norm_le_of_inner_le _ (mul_nonneg w4 hsM) fun y => by
      have := s4 y; linarith [this]
  have na : ‖ContinuousLinearMap.adjoint T Z‖ ≤ (Real.sqrt 2 * M) * ‖Z‖ / 0.186 :=
    MoveW.norm_le_of_inner_le _ (div_nonneg (mul_nonneg hsM (norm_nonneg _)) (by norm_num)) fun y => by
      rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
      calc ‖inner ℂ Z (T y)‖ ≤ (Real.sqrt 2 * M) * ‖Z‖ * ‖y‖ / 0.186 := sa y
        _ = (Real.sqrt 2 * M) * ‖Z‖ / 0.186 * ‖y‖ := by ring
  have p4 : ‖inner ℂ U (ContinuousLinearMap.adjoint T Z)‖ = ‖inner ℂ Z (T U)‖ := by
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  simp only [norm_smul, inner_smul_right, norm_mul, hnLC]
  unfold chainSw at n4 s3
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc LC * ‖T U‖ ≤ LC * (weight 4 * (Real.sqrt 2 * M)) := mul_le_mul_of_nonneg_left n4 hLC.le
      _ = nonlinear S * weight 4 := by rw [← hLM]; ring
  · calc LC * ‖inner ℂ Z (T U)‖ ≤ LC * (weight 3 * (Real.sqrt 2 * M)) := mul_le_mul_of_nonneg_left s3 hLC.le
      _ = nonlinear S * weight 3 := by rw [← hLM]; ring
  · calc LC * ‖ContinuousLinearMap.adjoint T Z‖ ≤ LC * ((Real.sqrt 2 * M) * ‖Z‖ / 0.186) :=
          mul_le_mul_of_nonneg_left na hLC.le
      _ = nonlinear S * ‖Z‖ / 0.186 := by rw [← hLM]; ring
  · rw [p4]
    calc LC * ‖inner ℂ Z (T U)‖ ≤ LC * (weight 3 * (Real.sqrt 2 * M)) := mul_le_mul_of_nonneg_left s3 hLC.le
      _ = nonlinear S * weight 3 := by rw [← hLM]; ring

end Karman.Wake

#print axioms Karman.Wake.betaM_bound2
#print axioms Karman.Wake.baseRem_of
