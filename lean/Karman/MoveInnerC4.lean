import Karman.MovePairConcrete
import Karman.AnnulusIneq

/-!
# The inner L⁴ clause of `move_pair_concrete` from the C₄ annulus inequality

`move_pair_concrete` (and `variation_concrete_fields`) take, for the inner part of the movement field g′,
integrability of (|1_{r<1600} g′|²)² over Ω and the bound ∫ (|1_{r<1600} g′|²)² ≤ (66.5·a)⁴. Both follow
from `Annulus.c4_inequality` when g′ is Lipschitz, vanishes on r = 1, and has Dirichlet energy at most a² on
the annulus 1 < r < 1600 (Ω ∩ {r < 1600} is exactly that annulus).
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Set Filter Metric

lemma innerSet_inter_omega : innerSet ∩ Ω = Annulus.annulus 1600 := by
  ext x
  simp only [innerSet, Ω, Annulus.annulus, mem_inter_iff, mem_setOf_eq]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

lemma innerSet_subset_closedBall : innerSet ⊆ closedBall (0 : Point) 1600 := by
  intro x hx
  simp only [innerSet, mem_setOf_eq, radius] at hx
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg x.2])).trans hx.le
  · exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg x.1])).trans hx.le

/-- The inner L⁴ hypotheses `hinI`/`hin` of `move_pair_concrete` from the C₄ annulus inequality and a
Dirichlet-energy bound on the annulus 1 < r < 1600. -/
theorem inner_L4_of_c4 {φ : Point → Idx → ℝ} {K : NNReal} (hφ : LipschitzWith K φ)
    (h1 : ∀ x, radius x = 1 → φ x = 0) {e : ℝ}
    (he : ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ e ^ 2) :
    Integrable (fun x => (innerSet.indicator φ x 0 ^ 2 + innerSet.indicator φ x 1 ^ 2) ^ 2) dx ∧
    ∫ x, (innerSet.indicator φ x 0 ^ 2 + innerSet.indicator φ x 1 ^ 2) ^ 2 ∂dx ≤ (66.5 * e) ^ 4 := by
  have hf : (fun x => (innerSet.indicator φ x 0 ^ 2 + innerSet.indicator φ x 1 ^ 2) ^ 2)
      = innerSet.indicator (fun x => Annulus.normSq φ x ^ 2) := by
    funext x
    by_cases hx : x ∈ innerSet
    · simp [Set.indicator_of_mem hx, Annulus.normSq, Fin.sum_univ_two]
    · simp [Set.indicator_of_notMem hx]
  rw [hf]
  have hcont : Continuous (fun x => Annulus.normSq φ x ^ 2) := by
    unfold Annulus.normSq
    exact (continuous_finset_sum _ fun k _ => ((continuous_apply k).comp hφ.continuous).pow 2).pow 2
  have hon : IntegrableOn (fun x => Annulus.normSq φ x ^ 2) innerSet dx :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point) 1600)).mono
      innerSet_subset_closedBall Measure.restrict_le_self
  refine ⟨(integrable_indicator_iff measurableSet_innerSet).2 hon, ?_⟩
  rw [integral_indicator measurableSet_innerSet]
  have hdx : ∫ x in innerSet, Annulus.normSq φ x ^ 2 ∂dx
      = ∫ x in Annulus.annulus 1600, Annulus.normSq φ x ^ 2 := by
    rw [dx, Measure.restrict_restrict measurableSet_innerSet, innerSet_inter_omega]
  rw [hdx]
  have hc4 := Annulus.c4_inequality hφ h1
  have hG0 : 0 ≤ ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hG2 := pow_le_pow_left₀ hG0 he 2
  calc ∫ x in Annulus.annulus 1600, Annulus.normSq φ x ^ 2
      ≤ 66.5 ^ 4 * (∫ x in Annulus.annulus 1600, Annulus.gradSq φ x) ^ 2 := hc4
    _ ≤ 66.5 ^ 4 * (e ^ 2) ^ 2 := by gcongr
    _ = (66.5 * e) ^ 4 := by ring

#print axioms inner_L4_of_c4

end Karman.Wake
