import Karman.MoveWeightsSw2
import Karman.MoveWeightsOut2
import Karman.MoveRoot
import Karman.VariationC4

/-!
# The six `move_pair` slots (`MoveSlotsCert`) from the single (b) premise `MoveWeightsCertified`

`slots_certified`: at the selected root t (‖t‖ ≤ 1 by the choice in `selected`) and l ∈ J (‖s‖ ≤ 1/8), the six
slot clauses of `variation_concrete_c4` hold for any Lipschitz g′ vanishing on r = 1 with the C₄ energy bound and the
outer pointwise bound. `variation_certified`: `variation_concrete_c4` with those six clauses replaced by
`MoveWeightsCertified TA`.
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real Filter Metric
open scoped ENNReal ComplexConjugate Topology
open Karman.Wake TrialStream JetData

lemma norm_selected_le (j : ℂ → ℂ) : ‖selected j‖ ≤ 1 := by
  unfold selected
  split_ifs with h
  · exact mem_closedBall_zero_iff.1 h.choose_spec.1
  · simp

/-- **The six slots of `move_pair` from `MoveWeightsCertified`.** -/
theorem slots_certified (TA : TrialData.TrialArchive) (hC : MoveWeightsCertified TA)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) {l : ℝ} (hl : l ∈ J)
    (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0)
    (hm : Measurable φ) {B : ℝ} (hB : ∀ x k, |φ x k| ≤ B)
    (hE : ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ 0.000334 ^ 2)
    (hout : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ 0.00920 ^ 2) :
    let A := trialPencil TA W l
    let t := selected A.scalar
    let U := A.U t
    let Z := A.Z (star t)
    let W₁ := transOpOf (innerSet.indicator φ)
    let W₂ := transOpOf (innerSetᶜ.indicator φ)
    (‖inner ℂ Z (W₁ U)‖ ≤ chainSw 2 * 0.000334 ∧ ‖inner ℂ Z (W₂ U)‖ ≤ chainSw 8 * 0.00920) ∧
    (∀ x, ‖inner ℂ Z (W₁ x)‖ ≤ chainSw 1 * ‖x‖ / 0.186 * 0.000334 ∧
      ‖inner ℂ Z (W₂ x)‖ ≤ chainSw 7 * ‖x‖ / 0.186 * 0.00920) ∧
    (∀ y, ‖inner ℂ y (W₁ U)‖ ≤ chainSw 0 * ‖y‖ * 0.000334 ∧
      ‖inner ℂ y (W₂ U)‖ ≤ chainSw 6 * ‖y‖ * 0.00920) := by
  intro A t U Z W₁ W₂
  obtain ⟨h0, h1', h2, h6, h7, h8⟩ := hC
  have hs : ‖((l : ℂ) - LC) / H0‖ ≤ 1 := (scaled_norm_le hl).trans (by norm_num)
  have hss : ‖star (((l : ℂ) - LC) / H0)‖ ≤ 1 := by rw [norm_star]; exact hs
  have ht : ‖t‖ ≤ 1 := norm_selected_le _
  have hst : ‖star t‖ ≤ 1 := by rw [norm_star]; exact ht
  have haU : ∀ j : Fin 6, ‖monoC (((l : ℂ) - LC) / H0) t j‖ ≤ 1 := fun j => norm_monoC_le_one hs ht j
  have haZ : ∀ j : Fin 6, ‖monoC (star (((l : ℂ) - LC) / H0)) (star t) j‖ ≤ 1 :=
    fun j => norm_monoC_le_one hss hst j
  have he : (0 : ℝ) ≤ 0.000334 := by norm_num
  have hb : |(0.00920 : ℝ)| = 0.00920 := abs_of_pos (by norm_num)
  refine ⟨⟨slot_sw2 TA h2 W _ t haZ haU φ hφ h1 hm hB hE he, ?_⟩,
    fun x => ⟨slot_sw1 TA h1' W _ (star t) haZ φ hφ h1 hm hB hE he x, ?_⟩,
    fun y => ⟨slot_sw0 TA h0 W _ t haU φ hφ h1 hm hB hE he y, ?_⟩⟩
  · have := slot_sw8 TA h8 W _ (star t) t haZ haU φ hm hB hout; rwa [hb] at this
  · have := slot_sw7 TA h7 W _ (star t) haZ φ hm hB hout x; rwa [hb] at this
  · have := slot_sw6 TA h6 W _ t haU φ hm hB hout y; rwa [hb] at this

/-- **`variation_concrete_c4` with the six slot clauses discharged by `MoveWeightsCertified TA`.** -/
theorem variation_certified (TA : TrialData.TrialArchive) (hC : MoveWeightsCertified TA)
    (g : ℝ → Point → Idx → ℝ)
    (h : ∀ l ∈ J, ∃ (g' : ℝ → Point → Idx → ℝ) (u : Set ℝ),
      (∀ s, Measurable (g s)) ∧ (∀ s, Measurable (g' s)) ∧ (∀ s, ∃ B, ∀ x k, |g s x k| ≤ B) ∧
      (∀ s, ∃ B, ∀ x k, |g' s x k| ≤ B) ∧ u ∈ 𝓝 l ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
        |g s' x k - g s x k - (s' - s) * g' s x k| ≤ ε * |s' - s|) ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |g' s' x k - g' s x k| ≤ ε) ∧
      (∃ K : NNReal, LipschitzWith K (g' l)) ∧ (∀ x, radius x = 1 → g' l x = 0) ∧
      ∫ x in Annulus.annulus 1600, Annulus.gradSq (g' l) x ≤ 0.000334 ^ 2 ∧
      (∀ x, x ∉ innerSet → g' l x 0 ^ 2 + g' l x 1 ^ 2 ≤ 0.00920 ^ 2)) :
    ∀ l ∈ J,
      ContDiffAt ℝ 1 (fun s => realW (g s) s) l ∧
      (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (fun z => frozenWae (g l) l z) z) ∧
      let A := trialPencil TA (fun s => realW (g s) s) l
      let t := selected A.scalar
      let Wm := movement (trialPencil TA (fun s => realW (g s) s))
        (trialFrozen TA (fun l z => frozenWae (g l) l z)) l
      binder_type% data in (move_pair (G := ℂ) (H := ℂ)
        Wm (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920) := by
  refine variation_concrete_c4 TA g fun l hl => ?_
  obtain ⟨g', u, hgm, hg'm, hgB, hg'B, hu, hderiv, hcont, ⟨K, hK⟩, htr, hE, hout⟩ := h l hl
  obtain ⟨B, hB⟩ := hg'B l
  exact ⟨g', u, hgm, hg'm, hgB, hg'B, hu, hderiv, hcont, ⟨K, hK⟩, htr, hE, hout,
    slots_certified TA hC (fun s => realW (g s) s) hl (g' l) hK htr (hg'm l) hB hE hout⟩

#print axioms slots_certified
#print axioms variation_certified

end Karman.Wake.MoveW
