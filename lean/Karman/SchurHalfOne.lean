import Karman.SchurUnit
import Karman.SchurBeta
import Karman.SchurPositive

/-! # Schur estimate on the positive half-line at unit scale -/

open MeasureTheory Set

namespace Karman.Wake

/-- Inversion identifies the tail with the unit interval, so the quartic
integral bounds each of the two contributions. -/
theorem schur_half_one
    (h : (∫ x in Ioo (0 : ℝ) 1, 4 / Real.sqrt (1 - x ^ 4)) ≤ 5.5) :
    (∫ s in Ioi (0 : ℝ), 1 / (Real.sqrt |1 - s| * |s| ^ (0.75 : ℝ))) ≤ 11 := by
  let f (s : ℝ) := 1 / (Real.sqrt |1 - s| * |s| ^ (0.75 : ℝ))
  have hm : EqOn f (fun s : ℝ => 1 / (Real.sqrt (1 - s) * s ^ (0.75 : ℝ))) (Ioo 0 1) := by
    intro s hs
    dsimp only [f]
    rw [abs_of_pos hs.1, abs_of_pos (sub_pos.mpr hs.2)]
  have hp : EqOn f (fun s : ℝ => 1 / (Real.sqrt (s - 1) * s ^ (0.75 : ℝ))) (Ioi 1) := by
    intro s hs
    dsimp only [f]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs), abs_of_pos (zero_lt_one.trans hs)]
  obtain ⟨ib, eb⟩ := schur_beta_substitution schur_unit_integrable
  obtain ⟨ip, ep⟩ := schur_positive_substitution ib
  have imid : IntegrableOn f (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ib.congr_fun hm.symm measurableSet_Ioo
  have itail : IntegrableOn f (Ioi 1) := ip.congr_fun hp.symm measurableSet_Ioi
  change (∫ s in Ioi 0, f s) ≤ 11
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi imid itail,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hm,
    setIntegral_congr_fun measurableSet_Ioi hp, ep, eb]
  exact (add_le_add h h).trans (by norm_num)

#print axioms schur_half_one

end Karman.Wake
