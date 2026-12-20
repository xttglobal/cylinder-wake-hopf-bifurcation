import Karman.MoveSw8
import Karman.AnnulusCircle

/-!
# Slot sw2: ‖⟨Z, 𝒯(1_D g′) U⟩‖ ≤ ‖∇g′‖_{2,D} ∫_1^{1600} r √(log r) ‖D_Z|U|(r,·)‖_{L²_θ} dr

`transOp_both_le` with b = 1_D g′, then `Annulus.circle_l1` with w = D_Z |U|. Stated in `ℝ≥0∞` (no
finiteness side condition).
-/

noncomputable section
namespace Karman.Wake.Move.Sym
open MeasureTheory Complex Karman.Wake.VK Set Filter Real
open scoped ComplexConjugate ENNReal

variable (κ : ℝ) [hκ : Fact (0 < κ)]

/-- The weight D_Z |U| of slot sw2. -/
def wZU (Z U : Field ℂ) (x : Point) : ℝ :=
  (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD Z x i k‖ ^ 2)) *
    Real.sqrt (‖U x 0‖ ^ 2 + ‖U x 1‖ ^ 2)

theorem sw2_route (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ)
    (h1 : ∀ x, radius x = 1 → φ x = 0) (hb : Measurable (innerSet.indicator φ)) (B : ℝ)
    (hB : ∀ x k, |innerSet.indicator φ x k| ≤ B) (Z U : TestSol κ) :
    ENNReal.ofReal ‖inner ℂ (toVκ κ Z) (transOp κ (innerSet.indicator φ) hb B hB (toVκ κ U))‖ ≤
      (∫⁻ x in Annulus.annulus 1600, ENNReal.ofReal (Annulus.gradSq φ x)) ^ (1 / 2 : ℝ) *
        ∫⁻ r in Ioo 1 1600, ENNReal.ofReal r * (ENNReal.ofReal (√(log r)) *
          (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (wZU Z.val U.val (Annulus.pol r θ)) ^ 2) ^ (1 / 2 : ℝ)) := by
  have hUc : Continuous U.val := U.lip.continuous
  have hwm : Measurable (wZU Z.val U.val) := by
    unfold wZU
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (measurable_symD Z.val i k).norm.pow_const 2).sqrt).mul
      ((((continuous_apply 0).comp hUc).norm.pow 2).add
        (((continuous_apply 1).comp hUc).norm.pow 2)).sqrt.measurable
  have hpt : ∀ x, ENNReal.ofReal (bothInt Z.val U.val (innerSet.indicator φ) x) =
      innerSet.indicator (fun x => ENNReal.ofReal (Annulus.nrm φ x) *
        ENNReal.ofReal (wZU Z.val U.val x)) x := by
    intro x
    by_cases hx : x ∈ innerSet
    · simp only [bothInt, Set.indicator_of_mem hx, wZU]
      have he : φ x 0 ^ 2 + φ x 1 ^ 2 = Annulus.nrm φ x ^ 2 := by
        rw [Annulus.nrm_sq]; simp [Annulus.normSq, Fin.sum_univ_two]
      rw [he, Real.sqrt_sq (Annulus.nrm_nonneg _), ← ENNReal.ofReal_mul (Annulus.nrm_nonneg _)]
      congr 1; ring
    · simp [bothInt, Set.indicator_of_notMem hx]
  have hI := integrable_bothInt Z.lip U.lip hb hB
  calc ENNReal.ofReal ‖inner ℂ (toVκ κ Z) (transOp κ (innerSet.indicator φ) hb B hB (toVκ κ U))‖
      ≤ ENNReal.ofReal (∫ x, bothInt Z.val U.val (innerSet.indicator φ) x ∂dx) :=
        ENNReal.ofReal_le_ofReal (transOp_both_le κ _ hb B hB Z U)
    _ = ∫⁻ x, ENNReal.ofReal (bothInt Z.val U.val (innerSet.indicator φ) x) ∂dx :=
        ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x => bothInt_nonneg _ _ _ _)
    _ = ∫⁻ x in Annulus.annulus 1600, ENNReal.ofReal (Annulus.nrm φ x) *
          ENNReal.ofReal (wZU Z.val U.val x) := by
        simp_rw [hpt]
        rw [lintegral_indicator measurableSet_innerSet, dx,
          Measure.restrict_restrict measurableSet_innerSet, innerSet_inter_omega]
    _ ≤ _ := Annulus.circle_l1 hφ h1 hwm.ennreal_ofReal

#print axioms sw2_route

end Karman.Wake.Move.Sym
