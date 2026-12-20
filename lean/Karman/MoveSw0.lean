import Karman.MoveTrial
import Karman.MoveInnerC4

/-!
# The sw0 route: ‖⟨z, 𝒯(1_D g′) v⟩‖ ≤ ‖z‖ · ‖∇g′‖_{2,D} · T_D(v)

`moving-weights-spec.md`, slot sw0: for a trial field v with a radial majorant |v(x)| ≤ F(|x|) on the annulus
D = {1 < r < 1600}, and g′ Lipschitz with zero trace on r = 1,
‖⟨z, 𝒯(1_D g′) v⟩‖ ≤ ‖z‖ · (∫_D |∇g′|²)^{1/2} · (∫_1^{1600} r log r F²)^{1/2}.
`transOp_trial_le` (the pairing with v fixed) + Ω ∩ {r < 1600} = D + `Annulus.weighted_l2` (the T_D form).
-/

noncomputable section
namespace Karman.Wake.Move.Sym
open MeasureTheory Complex Karman.Wake.VK Set Filter

variable (κ : ℝ) [hκ : Fact (0 < κ)]

theorem sw0_route (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ)
    (h1 : ∀ x, radius x = 1 → φ x = 0) (hb : Measurable (innerSet.indicator φ)) (B : ℝ)
    (hB : ∀ x k, |innerSet.indicator φ x k| ≤ B) (v : TestSol κ) {F : ℝ → ℝ}
    (hm : ∀ x ∈ Annulus.annulus 1600, Real.sqrt (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ≤ F (radius x))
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
  exact Annulus.weighted_l2 hφ h1 hmc.aestronglyMeasurable
    (fun x hx => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hm x hx) hF

/-- Slot sw6: ‖⟨z, 𝒯(1_O g′) v⟩‖ ≤ ‖z‖ · |b| · ‖v‖_{2,O}, O = {r ≥ 1600}, when |g′|² ≤ b² on O. -/
theorem sw6_route (φ : Point → Idx → ℝ) (hb : Measurable (innerSetᶜ.indicator φ)) (B : ℝ)
    (hB : ∀ x k, |innerSetᶜ.indicator φ x k| ≤ B) (v : TestSol κ) {b : ℝ}
    (hout : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ b ^ 2)
    (hvi : IntegrableOn (fun x => ‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) innerSetᶜ dx) (z : Vκ κ) :
    ‖inner ℂ z (transOp κ (innerSetᶜ.indicator φ) hb B hB (toVκ κ v))‖ ≤
      ‖z‖ * (|b| * Real.sqrt (∫ x in innerSetᶜ, ‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2 ∂dx)) := by
  refine (transOp_trial_le κ _ hb B hB v z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg b)]
  apply Real.sqrt_le_sqrt
  have hms := measurableSet_innerSet.compl
  have hgi : Integrable (innerSetᶜ.indicator (fun x => b ^ 2 * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2))) dx :=
    (integrable_indicator_iff hms).2 (hvi.const_mul _)
  calc ∫ x, (innerSetᶜ.indicator φ x 0 ^ 2 + innerSetᶜ.indicator φ x 1 ^ 2) *
          (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ∂dx
      ≤ ∫ x, innerSetᶜ.indicator (fun x => b ^ 2 * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2)) x ∂dx := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hgi
          (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ innerSetᶜ
        · simp only [Set.indicator_of_mem hx]
          exact mul_le_mul_of_nonneg_right (hout x hx) (by positivity)
        · simp [Set.indicator_of_notMem hx]
    _ = b ^ 2 * ∫ x in innerSetᶜ, ‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2 ∂dx := by
        rw [integral_indicator hms, integral_const_mul]

lemma measurable_symD (u : Field ℂ) (i k : Idx) : Measurable (fun x => symD u x i k) := by
  have hpd : ∀ i k : Idx, Measurable (fun x => partialD i u x k) := fun i k =>
    (measurable_fderiv_apply_const ℝ u (axis i)).eval
  unfold symD
  exact ((hpd i k).add (hpd k i)).div_const 2

/-- Slot sw1: Z a trial field with D_Z = (2Σ|sym∇Z|²)^{1/2} ≤ F(|x|) on 1 < r < 1600, g′ Lipschitz with zero
trace: ‖⟨Z, 𝒯(1_D g′) x⟩‖ ≤ ‖∇g′‖_{2,D} · (∫_1^{1600} r log r F²)^{1/2} · ‖ι x‖. -/
theorem sw1_route (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ)
    (h1 : ∀ x, radius x = 1 → φ x = 0) (hb : Measurable (innerSet.indicator φ)) (B : ℝ)
    (hB : ∀ x k, |innerSet.indicator φ x k| ≤ B) (Z : TestSol κ) {F : ℝ → ℝ}
    (hm : ∀ x ∈ Annulus.annulus 1600,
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
  exact Annulus.weighted_l2 hφ h1 hmm.aestronglyMeasurable
    (fun x hx => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hm x hx) hF

/-- Slot sw7: ‖⟨Z, 𝒯(1_O g′) x⟩‖ ≤ |b| · ‖D_Z‖_{2,O} · ‖ι x‖ when |g′|² ≤ b² on O. -/
theorem sw7_route (φ : Point → Idx → ℝ) (hb : Measurable (innerSetᶜ.indicator φ)) (B : ℝ)
    (hB : ∀ x k, |innerSetᶜ.indicator φ x k| ≤ B) (Z : TestSol κ) {b : ℝ}
    (hout : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ b ^ 2)
    (hZi : IntegrableOn (fun x => 2 * ∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2) innerSetᶜ dx)
    (v : Vκ κ) :
    ‖inner ℂ (toVκ κ Z) (transOp κ (innerSetᶜ.indicator φ) hb B hB v)‖ ≤
      |b| * Real.sqrt (∫ x in innerSetᶜ, 2 * ∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2 ∂dx) *
        ‖ι κ v‖ := by
  refine (transOp_trial_left_le κ _ hb B hB Z v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg b)]
  apply Real.sqrt_le_sqrt
  have hms := measurableSet_innerSet.compl
  have hgi : Integrable (innerSetᶜ.indicator
      (fun x => b ^ 2 * (2 * ∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2))) dx :=
    (integrable_indicator_iff hms).2 (hZi.const_mul _)
  calc ∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2) *
          (innerSetᶜ.indicator φ x 0 ^ 2 + innerSetᶜ.indicator φ x 1 ^ 2) ∂dx
      ≤ ∫ x, innerSetᶜ.indicator
          (fun x => b ^ 2 * (2 * ∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2)) x ∂dx := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hgi
          (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ innerSetᶜ
        · simp only [Set.indicator_of_mem hx]
          rw [mul_comm (b ^ 2)]
          exact mul_le_mul_of_nonneg_left (hout x hx) (by positivity)
        · simp [Set.indicator_of_notMem hx]
    _ = b ^ 2 * ∫ x in innerSetᶜ, 2 * ∑ i : Idx, ∑ k : Idx, ‖symD Z.val x i k‖ ^ 2 ∂dx := by
        rw [integral_indicator hms, integral_const_mul]

#print axioms sw0_route
#print axioms sw6_route
#print axioms sw1_route
#print axioms sw7_route

end Karman.Wake.Move.Sym
