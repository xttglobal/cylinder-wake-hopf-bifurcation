import Karman.FrozenHolo
import Karman.MoveInnerC4

/-!
# The variation binder with the inner L⁴ clause from the C₄ inequality

`variation_concrete_fields` with `hinI`/`hin` replaced by: g′(λ) Lipschitz, zero on r = 1, and
∫_{1<r<1600} |∇g′(λ)|² ≤ 0.000334² (`inner_L4_of_c4`).
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Filter Metric
open scoped Topology

/-- `variation_concrete_fields` with the inner L⁴ clause discharged by the C₄ annulus inequality. -/
theorem variation_concrete_c4 (TA : TrialData.TrialArchive) (g : ℝ → Point → Idx → ℝ)
    (h : ∀ l ∈ J, ∃ (g' : ℝ → Point → Idx → ℝ) (u : Set ℝ),
      (∀ s, Measurable (g s)) ∧ (∀ s, Measurable (g' s)) ∧ (∀ s, ∃ B, ∀ x k, |g s x k| ≤ B) ∧
      (∀ s, ∃ B, ∀ x k, |g' s x k| ≤ B) ∧ u ∈ 𝓝 l ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
        |g s' x k - g s x k - (s' - s) * g' s x k| ≤ ε * |s' - s|) ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |g' s' x k - g' s x k| ≤ ε) ∧
      (∃ K : NNReal, LipschitzWith K (g' l)) ∧ (∀ x, radius x = 1 → g' l x = 0) ∧
      ∫ x in Annulus.annulus 1600, Annulus.gradSq (g' l) x ≤ 0.000334 ^ 2 ∧
      (∀ x, x ∉ innerSet → g' l x 0 ^ 2 + g' l x 1 ^ 2 ≤ 0.00920 ^ 2) ∧
      let A := trialPencil TA (fun s => realW (g s) s) l
      let t := selected A.scalar
      let U := A.U t
      let Z := A.Z (star t)
      let W₁ := transOpOf (innerSet.indicator (g' l))
      let W₂ := transOpOf (innerSetᶜ.indicator (g' l))
      (‖inner ℂ Z (W₁ U)‖ ≤ chainSw 2 * 0.000334 ∧ ‖inner ℂ Z (W₂ U)‖ ≤ chainSw 8 * 0.00920) ∧
      (∀ x, ‖inner ℂ Z (W₁ x)‖ ≤ chainSw 1 * ‖x‖ / 0.186 * 0.000334 ∧
        ‖inner ℂ Z (W₂ x)‖ ≤ chainSw 7 * ‖x‖ / 0.186 * 0.00920) ∧
      (∀ y, ‖inner ℂ y (W₁ U)‖ ≤ chainSw 0 * ‖y‖ * 0.000334 ∧
        ‖inner ℂ y (W₂ U)‖ ≤ chainSw 6 * ‖y‖ * 0.00920)) :
    ∀ l ∈ J,
      ContDiffAt ℝ 1 (fun s => realW (g s) s) l ∧
      (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (fun z => frozenWae (g l) l z) z) ∧
      let A := trialPencil TA (fun s => realW (g s) s) l
      let t := selected A.scalar
      let Wm := movement (trialPencil TA (fun s => realW (g s) s))
        (trialFrozen TA (fun l z => frozenWae (g l) l z)) l
      binder_type% data in (move_pair (G := ℂ) (H := ℂ)
        Wm (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920) := by
  refine variation_concrete_fields TA g fun l hl => ?_
  obtain ⟨g', u, hgm, hg'm, hgB, hg'B, hu, hderiv, hcont, ⟨K, hK⟩, htr, hE, hout, hUZ, hZ, hU⟩ := h l hl
  obtain ⟨hinI, hin⟩ := inner_L4_of_c4 hK htr hE
  exact ⟨g', u, hgm, hg'm, hgB, hg'B, hu, hderiv, hcont, hinI, hin, hout, hUZ, hZ, hU⟩

#print axioms variation_concrete_c4

end Karman.Wake
