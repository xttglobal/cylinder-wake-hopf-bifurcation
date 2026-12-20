import Karman.MoveSlotsCert
import Karman.SpeedC4

/-!
# The `speed` block from the (b) premise `MoveWeightsCertified`

`slots_at`: the six slot bounds of `slots_certified` with general energy and outer constants a, b ≥ 0.
`speed_certified`: `speed_block` at l ∈ J (every crossing lies in J) with sw = `chainSw`, a = .00000684,
b = .000466, its six trial-bound hypotheses discharged by `slots_at`.
-/

noncomputable section
namespace Karman.Wake.MoveW
open MeasureTheory Set Real Filter Metric
open scoped ENNReal ComplexConjugate Topology
open Karman.Wake TrialStream JetData

/-- The six slots with general constants a (energy on D) and b (sup on O). -/
theorem slots_at (TA : TrialData.TrialArchive) (hC : MoveWeightsCertified TA)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) {l : ℝ} (hl : l ∈ J)
    (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0)
    (hm : Measurable φ) {B : ℝ} (hB : ∀ x k, |φ x k| ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hE : ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ a ^ 2)
    (hout : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ b ^ 2) :
    let A := trialPencil TA W l
    let t := selected A.scalar
    let U := A.U t
    let Z := A.Z (star t)
    let W₁ := transOpOf (innerSet.indicator φ)
    let W₂ := transOpOf (innerSetᶜ.indicator φ)
    (‖inner ℂ Z (W₁ U)‖ ≤ chainSw 2 * a ∧ ‖inner ℂ Z (W₂ U)‖ ≤ chainSw 8 * b) ∧
    (∀ x, ‖inner ℂ Z (W₁ x)‖ ≤ chainSw 1 * ‖x‖ / 0.186 * a ∧
      ‖inner ℂ Z (W₂ x)‖ ≤ chainSw 7 * ‖x‖ / 0.186 * b) ∧
    (∀ y, ‖inner ℂ y (W₁ U)‖ ≤ chainSw 0 * ‖y‖ * a ∧
      ‖inner ℂ y (W₂ U)‖ ≤ chainSw 6 * ‖y‖ * b) := by
  intro A t U Z W₁ W₂
  obtain ⟨h0, h1', h2, h6, h7, h8⟩ := hC
  have hs : ‖((l : ℂ) - LC) / H0‖ ≤ 1 := (scaled_norm_le hl).trans (by norm_num)
  have hss : ‖star (((l : ℂ) - LC) / H0)‖ ≤ 1 := by rw [norm_star]; exact hs
  have ht : ‖t‖ ≤ 1 := norm_selected_le _
  have hst : ‖star t‖ ≤ 1 := by rw [norm_star]; exact ht
  have haU : ∀ j : Fin 6, ‖monoC (((l : ℂ) - LC) / H0) t j‖ ≤ 1 := fun j => norm_monoC_le_one hs ht j
  have haZ : ∀ j : Fin 6, ‖monoC (star (((l : ℂ) - LC) / H0)) (star t) j‖ ≤ 1 :=
    fun j => norm_monoC_le_one hss hst j
  have hab : |b| = b := abs_of_nonneg hb
  refine ⟨⟨slot_sw2 TA h2 W _ t haZ haU φ hφ h1 hm hB hE ha, ?_⟩,
    fun x => ⟨slot_sw1 TA h1' W _ (star t) haZ φ hφ h1 hm hB hE ha x, ?_⟩,
    fun y => ⟨slot_sw0 TA h0 W _ t haU φ hφ h1 hm hB hE ha y, ?_⟩⟩
  · have := slot_sw8 TA h8 W _ (star t) t haZ haU φ hm hB hout; rwa [hab] at this
  · have := slot_sw7 TA h7 W _ (star t) haZ φ hm hB hout x; rwa [hab] at this
  · have := slot_sw6 TA h6 W _ t haU φ hm hB hout y; rwa [hab] at this

/-- **The `speed` block at l ∈ J from `MoveWeightsCertified`** and the field statements on g′ at l. -/
theorem speed_certified (TA : TrialData.TrialArchive) (hC : MoveWeightsCertified TA)
    (g : ℝ → Point → Idx → ℝ) {l : ℝ} (hl : l ∈ J)
    (g' : Point → Idx → ℝ) (hg'm : Measurable g') {B : ℝ} (hg'B : ∀ x k, |g' x k| ≤ B)
    (hder : HasDerivAt (fun s => transOpOf (g s)) (transOpOf g') l)
    {K : NNReal} (hK : LipschitzWith K g') (htr : ∀ x, radius x = 1 → g' x = 0)
    (hE : ∫ x in Annulus.annulus 1600, Annulus.gradSq g' x ≤ 0.00000684 ^ 2)
    (hout : ∀ x, x ∉ innerSet → g' x 0 ^ 2 + g' x 1 ^ 2 ≤ 0.000466 ^ 2) :
    let A := trialPencil TA (fun s => realW (g s) s) l
    let t := selected A.scalar
    let W := movement (trialPencil TA (fun s => realW (g s) s))
      (trialFrozen TA (fun l z => frozenWae (g l) l z)) l
    ((∃ u v : ℂ, inner ℂ (A.Z (star t)) (W (A.U t)) = (LC : ℂ) * (u + v) ∧
        ‖u‖ ≤ chainSw 2 * 0.00000684 ∧ ‖v‖ ≤ chainSw 8 * 0.000466) ∧
      (∀ x, ∃ u v : ℂ, inner ℂ (A.Z (star t)) (W x) = (LC : ℂ) * (u + v) ∧
        ‖u‖ ≤ chainSw 1 * ‖x‖ / 0.186 * 0.00000684 ∧ ‖v‖ ≤ chainSw 7 * ‖x‖ / 0.186 * 0.000466) ∧
      (∀ y, ∃ u v : ℂ, inner ℂ y (W (A.U t)) = (LC : ℂ) * (u + v) ∧
        ‖u‖ ≤ chainSw 0 * ‖y‖ * 0.00000684 ∧ ‖v‖ ≤ chainSw 6 * ‖y‖ * 0.000466) ∧
      (∀ x y, ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ) * (u + v) ∧
        ‖u‖ ≤ 92 * ‖x‖ * ‖y‖ * 0.00000684 ∧ ‖v‖ ≤ ‖x‖ * ‖y‖ / 0.186 * 0.000466)) := by
  have hl1 : 1 < l := by have := hl.1; norm_num at this ⊢; linarith
  obtain ⟨hUZ, hZ, hU⟩ := slots_at TA hC (fun s => realW (g s) s) hl g' hK htr hg'm hg'B
    (by norm_num : (0 : ℝ) ≤ 0.00000684) (by norm_num : (0 : ℝ) ≤ 0.000466) hE hout
  exact speed_block TA g hl1 chainSw (by norm_num) (by norm_num) g' hg'm hg'B hder hK htr hE hout hUZ hZ hU

/-- **The `speed` binder's `move_pair` data at l ∈ J** (a = .00000684, b = .000466) from `MoveWeightsCertified` and
the field statements on g′ at l. -/
theorem speed_move_pair (TA : TrialData.TrialArchive) (hC : MoveWeightsCertified TA)
    (g : ℝ → Point → Idx → ℝ) {l : ℝ} (hl : l ∈ J)
    (g' : Point → Idx → ℝ) (hg'm : Measurable g') {B : ℝ} (hg'B : ∀ x k, |g' x k| ≤ B)
    (hder : HasDerivAt (fun s => transOpOf (g s)) (transOpOf g') l)
    {K : NNReal} (hK : LipschitzWith K g') (htr : ∀ x, radius x = 1 → g' x = 0)
    (hE : ∫ x in Annulus.annulus 1600, Annulus.gradSq g' x ≤ 0.00000684 ^ 2)
    (hout : ∀ x, x ∉ innerSet → g' x 0 ^ 2 + g' x 1 ^ 2 ≤ 0.000466 ^ 2) :
    let A := trialPencil TA (fun s => realW (g s) s) l
    let t := selected A.scalar
    let Wm := movement (trialPencil TA (fun s => realW (g s) s))
      (trialFrozen TA (fun l z => frozenWae (g l) l z)) l
    binder_type% data in (move_pair (G := ℂ) (H := ℂ)
      Wm (A.U t) (A.Z (star t)) chainSw 0.00000684 0.000466) := by
  intro A t Wm
  have hl1 : 1 < l := by have := hl.1; norm_num at this ⊢; linarith
  have hWfd : DifferentiableAt ℂ (fun z => frozenWae (g l) l z) (l : ℂ) :=
    (frozenWae_contDiffAt (g l) hl1 (mem_closedBall_self (by norm_num))).differentiableAt (by norm_num)
  obtain ⟨hinI, hin⟩ := inner_L4_of_c4 hK htr hE
  obtain ⟨hUZ, hZ, hU⟩ := slots_at TA hC (fun s => realW (g s) s) hl g' hK htr hg'm hg'B
    (by norm_num : (0 : ℝ) ≤ 0.00000684) (by norm_num : (0 : ℝ) ≤ 0.000466) hE hout
  exact move_pair_concrete TA g (by linarith) g' hg'm hg'B hder hWfd (by norm_num) (by norm_num) hinI hin hout
    _ _ chainSw hUZ hZ hU

#print axioms speed_move_pair

#print axioms slots_at
#print axioms speed_certified

end Karman.Wake.MoveW
