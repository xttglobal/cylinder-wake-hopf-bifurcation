import Karman.SchurUnit
import Karman.SchurBeta
import Karman.SchurPositive
import Karman.SchurNegative
import Karman.SchurScale

/-! # Whole-line Schur estimate for the wake kernel -/

open MeasureTheory Set

namespace Karman.Wake

/-- At unit scale the reflected negative half-line contributes at most eight,
and the two positive intervals contribute at most six each. -/
theorem schur_line (t : ℝ) (ht : t ≠ 0) :
    (∫ s : ℝ, 1 / (Real.sqrt |t - s| * |s| ^ (0.75 : ℝ))) ≤ 20 / |t| ^ (0.25 : ℝ) := by
  apply schur_scale t ht
  let f (s : ℝ) := 1 / (Real.sqrt |1 - s| * |s| ^ (0.75 : ℝ))
  have hn : EqOn (fun s => f (-s))
      (fun s : ℝ => 1 / (Real.sqrt (1 + s) * s ^ (0.75 : ℝ))) (Ioi 0) := by
    intro s hs
    have hs' : 0 < s := hs
    dsimp only [f]
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hs', abs_of_pos (add_pos zero_lt_one hs')]
  have hm : EqOn f (fun s : ℝ => 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) (Ioo 0 1) := by
    intro s hs
    dsimp only [f]
    rw [abs_of_pos hs.1, abs_of_pos (sub_pos.mpr hs.2)]
  have hp : EqOn f (fun s : ℝ => 1 / (Real.sqrt (s - 1) * s ^ (0.75 : ℝ))) (Ioi 1) := by
    intro s hs
    dsimp only [f]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs), abs_of_pos (zero_lt_one.trans hs)]
  have ib := schur_beta_integrable schur_unit_integrable
  have hb := schur_beta schur_unit_integrable schur_unit
  have ineg : IntegrableOn f (Iic 0) := by
    rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding, neg_preimage, neg_Iic, neg_zero,
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact schur_negative_integrable.congr_fun hn.symm measurableSet_Ioi
  have imid : IntegrableOn f (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ib.congr_fun hm.symm measurableSet_Ioo
  have itail : IntegrableOn f (Ioi 1) :=
    (schur_positive_integrable ib).congr_fun hp.symm measurableSet_Ioi
  have ipos : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact imid.union itail
  have hreflect := integral_comp_neg_Ioi 0 f
  rw [neg_zero] at hreflect
  change (∫ s, f s) ≤ 20
  rw [← intervalIntegral.integral_Iic_add_Ioi ineg ipos,
    ← intervalIntegral.integral_interval_add_Ioi ipos itail,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← hreflect, setIntegral_congr_fun measurableSet_Ioi hn,
    setIntegral_congr_fun measurableSet_Ioo hm, setIntegral_congr_fun measurableSet_Ioi hp]
  exact (add_le_add schur_negative (add_le_add hb (schur_positive ib hb))).trans (by norm_num)

#print axioms schur_line

end Karman.Wake
