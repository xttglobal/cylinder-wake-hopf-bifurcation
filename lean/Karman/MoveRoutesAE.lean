import Karman.MoveSw0

/-!
# The radial-majorant routes sw0, sw1 with the majorant holding almost everywhere

`sw0_route` and `sw1_route` ask for |v(x)| ≤ F(|x|) (resp. D_Z(x) ≤ F(|x|)) at every x of the annulus. The bounds the
jet record supplies are per open cell of the trial mesh; the grid lines are null, and on them the strain of a
C^{1,1} stream need not be the cell polynomial's. Here the majorant is required only a.e. (with F ≥ 0), by replacing
m with m' = m on {|m| ≤ F(|x|)} and 0 elsewhere (`weighted_l2_ae`).
-/

noncomputable section
namespace Karman.Wake.Move.Sym
open MeasureTheory Complex Karman.Wake.VK Set Filter

/-- `Annulus.weighted_l2` with the majorant a.e. and F ≥ 0. -/
theorem weighted_l2_ae {φ : Point → Idx → ℝ} {K : NNReal} (hφ : LipschitzWith K φ)
    (h1 : ∀ x, radius x = 1 → φ x = 0) {R : ℝ} {m : Point → ℝ}
    (hmm : AEStronglyMeasurable m (volume.restrict (Annulus.annulus R))) {F : ℝ → ℝ} (hF0 : ∀ r, 1 < r → 0 ≤ F r)
    (hm : ∀ᵐ x ∂(volume.restrict (Annulus.annulus R)), |m x| ≤ F (radius x))
    (hF : IntegrableOn (fun r => r * Real.log r * F r ^ 2) (Ioo 1 R)) :
    ∫ x in Annulus.annulus R, Annulus.normSq φ x * m x ^ 2 ≤
      (∫ x in Annulus.annulus R, Annulus.gradSq φ x) * ∫ r in Ioo 1 R, r * Real.log r * F r ^ 2 := by
  classical
  set m' : Point → ℝ := fun x => if |m x| ≤ F (radius x) then m x else 0 with hm'def
  have heq : m' =ᵐ[volume.restrict (Annulus.annulus R)] m := by
    filter_upwards [hm] with x hx
    simp only [hm'def, if_pos hx]
  have hpt : ∀ x ∈ Annulus.annulus R, |m' x| ≤ F (radius x) := fun x hx => by
    simp only [hm'def]
    split_ifs with h
    · exact h
    · rw [abs_zero]; exact hF0 _ hx.1
  have hI : ∫ x in Annulus.annulus R, Annulus.normSq φ x * m x ^ 2 =
      ∫ x in Annulus.annulus R, Annulus.normSq φ x * m' x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [heq] with x hx
    rw [hx]
  rw [hI]
  exact Annulus.weighted_l2 hφ h1 (hmm.congr heq.symm) hpt hF

variable (κ : ℝ) [hκ : Fact (0 < κ)]

/-- `sw0_route` with the radial majorant a.e. on the annulus. -/
theorem sw0_route_ae (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ)
    (h1 : ∀ x, radius x = 1 → φ x = 0) (hb : Measurable (innerSet.indicator φ)) (B : ℝ)
    (hB : ∀ x k, |innerSet.indicator φ x k| ≤ B) (v : TestSol κ) {F : ℝ → ℝ} (hF0 : ∀ r, 1 < r → 0 ≤ F r)
    (hm : ∀ᵐ x ∂(volume.restrict (Annulus.annulus 1600)),
      Real.sqrt (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ≤ F (radius x))
    (hF : IntegrableOn (fun r => r * Real.log r * F r ^ 2) (Ioo 1 1600)) (z : Vκ κ) :
    ‖inner ℂ z (transOp κ (innerSet.indicator φ) hb B hB (toVκ κ v))‖ ≤
      ‖z‖ * (Real.sqrt (∫ x in Annulus.annulus 1600, Annulus.gradSq φ x) *
        Real.sqrt (∫ r in Ioo 1 1600, r * Real.log r * F r ^ 2)) := by
  refine (transOp_trial_le κ _ hb B hB v z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
  have hG0 : 0 ≤ ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [← Real.sqrt_mul hG0]
  apply Real.sqrt_le_sqrt
  set m : Point → ℝ := fun x => Real.sqrt (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) with hmdef
  have hint : (fun x => (innerSet.indicator φ x 0 ^ 2 + innerSet.indicator φ x 1 ^ 2) *
      (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2)) = innerSet.indicator (fun x => Annulus.normSq φ x * m x ^ 2) := by
    funext x
    by_cases hx : x ∈ innerSet
    · simp only [Set.indicator_of_mem hx, hmdef]
      rw [Real.sq_sqrt (by positivity)]
      simp [Annulus.normSq, Fin.sum_univ_two]
    · simp [Set.indicator_of_notMem hx]
  rw [hint, integral_indicator measurableSet_innerSet, dx, Measure.restrict_restrict measurableSet_innerSet,
    innerSet_inter_omega]
  have hvc : Continuous v.val := v.lip.continuous
  have hmc : Continuous m := by
    simp only [hmdef]
    exact (((continuous_apply 0).comp hvc).norm.pow 2 |>.add
      (((continuous_apply 1).comp hvc).norm.pow 2)).sqrt
  refine weighted_l2_ae hφ h1 hmc.aestronglyMeasurable hF0 ?_ hF
  filter_upwards [hm] with x hx
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hx

/-- `sw1_route` with the radial majorant of D_Z a.e. on the annulus. -/
theorem sw1_route_ae (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ)
    (h1 : ∀ x, radius x = 1 → φ x = 0) (hb : Measurable (innerSet.indicator φ)) (B : ℝ)
    (hB : ∀ x k, |innerSet.indicator φ x k| ≤ B) (Z : TestSol κ) {F : ℝ → ℝ} (hF0 : ∀ r, 1 < r → 0 ≤ F r)
    (hm : ∀ᵐ x ∂(volume.restrict (Annulus.annulus 1600)),
      Real.sqrt (2 * ∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2) ≤ F (radius x))
    (hF : IntegrableOn (fun r => r * Real.log r * F r ^ 2) (Ioo 1 1600)) (v : Vκ κ) :
    ‖inner ℂ (toVκ κ Z) (transOp κ (innerSet.indicator φ) hb B hB v)‖ ≤
      Real.sqrt (∫ x in Annulus.annulus 1600, Annulus.gradSq φ x) *
        Real.sqrt (∫ r in Ioo 1 1600, r * Real.log r * F r ^ 2) * ‖ι κ v‖ := by
  refine (transOp_trial_left_le κ _ hb B hB Z v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hG0 : 0 ≤ ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [← Real.sqrt_mul hG0]
  apply Real.sqrt_le_sqrt
  set m : Point → ℝ := fun x => Real.sqrt (2 * ∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2) with hmdef
  have hint : (fun x => 2 * (∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2) *
      (innerSet.indicator φ x 0 ^ 2 + innerSet.indicator φ x 1 ^ 2)) =
      innerSet.indicator (fun x => Annulus.normSq φ x * m x ^ 2) := by
    funext x
    by_cases hx : x ∈ innerSet
    · simp only [Set.indicator_of_mem hx, hmdef]
      rw [Real.sq_sqrt (by positivity)]
      simp only [Annulus.normSq, Fin.sum_univ_two]
      ring
    · simp [Set.indicator_of_notMem hx]
  rw [hint, integral_indicator measurableSet_innerSet, dx, Measure.restrict_restrict measurableSet_innerSet,
    innerSet_inter_omega]
  have hmm : Measurable m := by
    simp only [hmdef]
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (measurable_symD Z.val i k).norm.pow_const 2)).sqrt
  refine weighted_l2_ae hφ h1 hmm.aestronglyMeasurable hF0 ?_ hF
  filter_upwards [hm] with x hx
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hx

#print axioms sw0_route_ae
#print axioms sw1_route_ae

end Karman.Wake.Move.Sym
