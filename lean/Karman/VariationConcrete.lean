import Karman.MovePairConcrete
import Karman.WRegularity
import Karman.BinderType
import Karman.BaseHoloExt

/-!
# `variation` of `cylinder_wake_concrete_blocks` from statements about fields

`variation_concrete` gives the whole `variation` binder (with MovIn = MovOut = ℂ) for the paper's blocks
W l = `realW (g l) l`, W_f l z = `frozenWae (g l) l z`, from:
* ess-sup C¹ of the correction g near l with derivative field g′ (an output of the steady groups);
* holomorphy of W_f(l, ·) on the closed disc of radius .014 (kept as stated);
* the inner L⁴ bound and the outer sup bound of g′(l) (a = .000334, b = .00920; with the C₄ inequality the inner
  one follows from ‖∇g′‖_{2,D} ≤ a);
* the six trial pairing bounds (Computation "moving" and the T_D inequality).
The movement identity and the two product bounds are proved (`move_pair_concrete`).
-/

namespace Karman.Wake
open MeasureTheory Filter Metric
open scoped Topology

/-- The derivative of s ↦ 𝒯(g s) at l from the ess-sup derivative of the field. -/
theorem hasDerivAt_transOpOf (g : ℝ → Point → Idx → ℝ) (g' : Point → Idx → ℝ) (hg : ∀ s, Measurable (g s))
    (hg' : Measurable g') (hB : ∀ s, ∃ B, ∀ x k, |g s x k| ≤ B) (hB' : ∃ B, ∀ x k, |g' x k| ≤ B) {l : ℝ}
    (hderiv : ∀ ε > 0, ∀ᶠ s' in 𝓝 l, ∀ᵐ x ∂dx, ∀ k,
      |g s' x k - g l x k - (s' - l) * g' x k| ≤ ε * |s' - l|) :
    HasDerivAt (fun s => transOpOf (g s)) (transOpOf g') l := by
  obtain ⟨B', hB'⟩ := hB'
  have hK : 0 ≤ Real.sqrt (8 / rotKappa 1) := Real.sqrt_nonneg _
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε' : 0 < ε / (Real.sqrt (8 / rotKappa 1) + 1) := div_pos hε (by positivity)
  filter_upwards [hderiv _ hε'] with s' hs'
  have h := VK.norm_transOp_comb_le (rotKappa 1) (hg s') (hg l) hg' (hB s').choose_spec
    (hB l).choose_spec hB' (s' - l) (mul_nonneg hε'.le (abs_nonneg _)) hs'
  rw [← transOpOf_eq (hg s') (hB s').choose_spec, ← transOpOf_eq (hg l) (hB l).choose_spec,
    ← transOpOf_eq hg' hB'] at h
  have hcast : (s' - l) • transOpOf g' = ((s' - l : ℝ) : ℂ) • transOpOf g' :=
    (Complex.coe_smul (s' - l) _).symm
  rw [hcast, Real.norm_eq_abs]
  calc _ ≤ Real.sqrt (8 / rotKappa 1) * (ε / (Real.sqrt (8 / rotKappa 1) + 1) * |s' - l|) := h
    _ ≤ ε * |s' - l| := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

/-- **`variation` for the paper's blocks, from field statements.** -/
theorem variation_concrete (TA : TrialData.TrialArchive) (g : ℝ → Point → Idx → ℝ)
    (h : ∀ l ∈ J, ∃ (g' : ℝ → Point → Idx → ℝ) (u : Set ℝ),
      (∀ s, Measurable (g s)) ∧ (∀ s, Measurable (g' s)) ∧ (∀ s, ∃ B, ∀ x k, |g s x k| ≤ B) ∧
      (∀ s, ∃ B, ∀ x k, |g' s x k| ≤ B) ∧ u ∈ 𝓝 l ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
        |g s' x k - g s x k - (s' - s) * g' s x k| ≤ ε * |s' - s|) ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |g' s' x k - g' s x k| ≤ ε) ∧
      (∀ z ∈ closedBall (l : ℂ) 0.014, ContDiffAt ℂ 1 (fun z => frozenWae (g l) l z) z) ∧
      Integrable (fun x => (innerSet.indicator (g' l) x 0 ^ 2 + innerSet.indicator (g' l) x 1 ^ 2) ^ 2) dx ∧
      ∫ x, (innerSet.indicator (g' l) x 0 ^ 2 + innerSet.indicator (g' l) x 1 ^ 2) ^ 2 ∂dx ≤
        (66.5 * 0.000334) ^ 4 ∧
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
  intro l hl
  obtain ⟨g', u, hgm, hg'm, hgB, hg'B, hu, hderiv, hcont, hWf, hinI, hin, hout,
    hUZ, hZ, hU⟩ := h l hl
  have hl0 : 0 < l := by
    have := hl.1; norm_num at this ⊢; linarith
  have hC1 := realW_contDiffAt g g' hgm hg'm hgB hg'B hu hderiv hcont (contDiffAt_baseTransport_pos hl0)
  have hder := hasDerivAt_transOpOf g (g' l) hgm (hg'm l) hgB (hg'B l)
    (hderiv l (mem_of_mem_nhds hu))
  have hWfd : DifferentiableAt ℂ (fun z => frozenWae (g l) l z) (l : ℂ) :=
    (hWf (l : ℂ) (mem_closedBall_self (by norm_num))).differentiableAt (by norm_num)
  obtain ⟨B, hB⟩ := hg'B l
  refine ⟨hC1, hWf, ?_⟩
  exact move_pair_concrete TA g hl0 (g' l) (hg'm l) hB hder hWfd (by norm_num) (by norm_num) hinI hin hout
    _ _ chainSw hUZ hZ hU

#print axioms hasDerivAt_transOpOf
#print axioms variation_concrete

end Karman.Wake
