import Karman.MoveWeightsSw2
import Karman.MoveWeightsOut2
import Karman.NestedChecks

/-!
# The steady-correction pieces of `RemOpen` from `MoveWeightsCertified`

In the decomposition of `RemOpen` (`BandRem.lean`), the pieces `a` and `b` are the transport by the steady correction
`g` (frozen at the real centre λ) inside and outside r = 1600, applied to the trial polynomial:
`a = λ_c 𝒯(1_D g) U`, `b = λ_c 𝒯(1_{Dᶜ} g) U`, and on the adjoint side `λ_c 𝒯(1_D g)* Z`, `λ_c 𝒯(1_{Dᶜ} g)* Z`. Their eight
bounds in `RemOpen` (`‖a‖ ≤ λ_c G w₀`, `|⟨Z,a⟩| ≤ λ_c G w₂`, `‖b‖ ≤ outer·w₆`, …) are the six slot lemmas
(`slot_sw0/1/2/6/7/8`, now for any complex `s`, so for the frozen pencils too) applied to `φ = g` with
`e = G` (the inner energy ∫_{1<r<1600} |∇g|² ≤ G²) and `|g| ≤ 2e-6` outside, plus duality in the inner product.
This is `jet.py:weights` on the same order streams: `A = λ_c·G·w`, `O = λ_c·2e-6·w` of `chain.py:62–66`.
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real
open scoped ENNReal ComplexConjugate InnerProduct
open Karman.Wake TrialStream JetData

/-- A vector whose pairing with every `y` is at most `c‖y‖` (`c ≥ 0`) has norm at most `c`. -/
theorem norm_le_of_inner_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ y, ‖inner ℂ y v‖ ≤ c * ‖y‖) : ‖v‖ ≤ c := by
  have hv := h v
  have e : ‖inner ℂ v v‖ = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [e] at hv
  nlinarith [norm_nonneg v]

/-- **The eight steady-correction bounds of `RemOpen`**, at any `s` and `t` with `|monoC| ≤ 1`. -/
theorem rem_ab (TA : TrialData.TrialArchive) (hC : MoveWeightsCertified TA) (s t : ℂ)
    (haU : ∀ j : Fin 6, ‖monoC s t j‖ ≤ 1) (haZ : ∀ j : Fin 6, ‖monoC (star s) (star t) j‖ ≤ 1)
    (g : Point → Idx → ℝ) {K : NNReal} (hg : LipschitzWith K g) (h1 : ∀ x, radius x = 1 → g x = 0)
    (hm : Measurable g) {B : ℝ} (hB : ∀ x k, |g x k| ≤ B) {G : ℝ} (hG : 0 ≤ G)
    (hE : ∫ x in Annulus.annulus 1600, Annulus.gradSq g x ≤ G ^ 2)
    (hout : ∀ x, x ∉ innerSet → g x 0 ^ 2 + g x 1 ^ 2 ≤ 0.000002 ^ 2) :
    let U := VK.trialU (trialV TA) s t
    let Z := VK.trialZ (trialV TA) s (star t)
    let T₁ := transOpOf (innerSet.indicator g)
    let T₂ := transOpOf (innerSetᶜ.indicator g)
    ‖(LC : ℂ) • T₁ U‖ ≤ LC * G * weight 0 ∧ ‖(LC : ℂ) • T₂ U‖ ≤ outer * weight 6 ∧
    ‖inner ℂ Z ((LC : ℂ) • T₁ U)‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ Z ((LC : ℂ) • T₂ U)‖ ≤ outer * weight 8 ∧
    ‖(LC : ℂ) • ContinuousLinearMap.adjoint T₁ Z‖ ≤ LC * G * weight 1 / 0.186 ∧
    ‖(LC : ℂ) • ContinuousLinearMap.adjoint T₂ Z‖ ≤ outer * weight 7 / 0.186 ∧
    ‖inner ℂ U ((LC : ℂ) • ContinuousLinearMap.adjoint T₁ Z)‖ ≤ LC * G * weight 2 ∧
    ‖inner ℂ U ((LC : ℂ) • ContinuousLinearMap.adjoint T₂ Z)‖ ≤ outer * weight 8 := by
  dsimp only
  obtain ⟨h0, h1', h2, h6, h7, h8⟩ := hC
  have hb : |(0.000002 : ℝ)| = 0.000002 := abs_of_pos (by norm_num)
  have hLC : (0 : ℝ) < LC := LC_pos
  have hnLC : ‖(LC : ℂ)‖ = LC := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  have ho : outer = LC * 0.000002 := rfl
  -- the six slots
  have s0 := slot_sw0 TA h0 0 s t haU g hg h1 hm hB hE hG
  have s1 := slot_sw1 TA h1' 0 s (star t) haZ g hg h1 hm hB hE hG
  have s2 := slot_sw2 TA h2 0 s t haZ haU g hg h1 hm hB hE hG
  have s6 := slot_sw6 TA h6 0 s t haU g hm hB hout
  have s7 := slot_sw7 TA h7 0 s (star t) haZ g hm hB hout
  have s8 := slot_sw8 TA h8 0 s (star t) t haZ haU g hm hB hout
  rw [hb] at s6 s7 s8
  set U := VK.trialU (trialV TA) s t
  set Z := VK.trialZ (trialV TA) s (star t)
  set T₁ := transOpOf (innerSet.indicator g)
  set T₂ := transOpOf (innerSetᶜ.indicator g)
  -- norms from pairings
  have w0 : 0 ≤ chainSw 0 := weight_nonneg (i := 0) (by norm_num)
  have w1 : 0 ≤ chainSw 1 := weight_nonneg (i := 1) (by norm_num)
  have w6 : 0 ≤ chainSw 6 := weight_nonneg (i := 6) (by norm_num)
  have w7 : 0 ≤ chainSw 7 := weight_nonneg (i := 7) (by norm_num)
  have n0 : ‖T₁ U‖ ≤ chainSw 0 * G :=
    norm_le_of_inner_le _ (mul_nonneg w0 hG) fun y => by have := s0 y; linarith [this]
  have n6 : ‖T₂ U‖ ≤ chainSw 6 * 0.000002 :=
    norm_le_of_inner_le _ (mul_nonneg w6 (by norm_num)) fun y => by have := s6 y; linarith [this]
  have n1 : ‖ContinuousLinearMap.adjoint T₁ Z‖ ≤ chainSw 1 / 0.186 * G :=
    norm_le_of_inner_le _ (mul_nonneg (div_nonneg w1 (by norm_num)) hG) fun y => by
      rw [ContinuousLinearMap.adjoint_inner_right]
      have := s1 y
      rw [norm_inner_symm]
      calc ‖inner ℂ Z (T₁ y)‖ ≤ chainSw 1 * ‖y‖ / 0.186 * G := this
        _ = chainSw 1 / 0.186 * G * ‖y‖ := by ring
  have n7 : ‖ContinuousLinearMap.adjoint T₂ Z‖ ≤ chainSw 7 / 0.186 * 0.000002 :=
    norm_le_of_inner_le _ (mul_nonneg (div_nonneg w7 (by norm_num)) (by norm_num)) fun y => by
      rw [ContinuousLinearMap.adjoint_inner_right]
      have := s7 y
      rw [norm_inner_symm]
      calc ‖inner ℂ Z (T₂ y)‖ ≤ chainSw 7 * ‖y‖ / 0.186 * 0.000002 := this
        _ = chainSw 7 / 0.186 * 0.000002 * ‖y‖ := by ring
  have p1 : ‖inner ℂ U (ContinuousLinearMap.adjoint T₁ Z)‖ = ‖inner ℂ Z (T₁ U)‖ := by
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have p2 : ‖inner ℂ U (ContinuousLinearMap.adjoint T₂ Z)‖ = ‖inner ℂ Z (T₂ U)‖ := by
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  simp only [norm_smul, inner_smul_right, norm_mul, hnLC]
  unfold chainSw at n0 n1 n6 n7 s2 s8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc LC * ‖T₁ U‖ ≤ LC * (weight 0 * G) := mul_le_mul_of_nonneg_left n0 hLC.le
      _ = LC * G * weight 0 := by ring
  · calc LC * ‖T₂ U‖ ≤ LC * (weight 6 * 0.000002) := mul_le_mul_of_nonneg_left n6 hLC.le
      _ = outer * weight 6 := by rw [ho]; ring
  · calc LC * ‖inner ℂ Z (T₁ U)‖ ≤ LC * (weight 2 * G) := mul_le_mul_of_nonneg_left s2 hLC.le
      _ = LC * G * weight 2 := by ring
  · calc LC * ‖inner ℂ Z (T₂ U)‖ ≤ LC * (weight 8 * 0.000002) := mul_le_mul_of_nonneg_left s8 hLC.le
      _ = outer * weight 8 := by rw [ho]; ring
  · calc LC * ‖ContinuousLinearMap.adjoint T₁ Z‖ ≤ LC * (weight 1 / 0.186 * G) :=
          mul_le_mul_of_nonneg_left n1 hLC.le
      _ = LC * G * weight 1 / 0.186 := by ring
  · calc LC * ‖ContinuousLinearMap.adjoint T₂ Z‖ ≤ LC * (weight 7 / 0.186 * 0.000002) :=
          mul_le_mul_of_nonneg_left n7 hLC.le
      _ = outer * weight 7 / 0.186 := by rw [ho]; ring
  · rw [p1]
    calc LC * ‖inner ℂ Z (T₁ U)‖ ≤ LC * (weight 2 * G) := mul_le_mul_of_nonneg_left s2 hLC.le
      _ = LC * G * weight 2 := by ring
  · rw [p2]
    calc LC * ‖inner ℂ Z (T₂ U)‖ ≤ LC * (weight 8 * 0.000002) := mul_le_mul_of_nonneg_left s8 hLC.le
      _ = outer * weight 8 := by rw [ho]; ring

#print axioms rem_ab

end Karman.Wake.MoveW
