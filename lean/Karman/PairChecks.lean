import Karman.PairData
import Karman.JetData
import Karman.CompFit

/-! hShift and hComp on the stored words: pairMove, pairTr (pairing.py) and compCost (side.py, norm_data)
evaluated from `JetData.table`. -/

namespace Karman.Wake
open JetData

private theorem vv_0_1 : vv 0 1 = (2742570255021143 : ℝ) / 2 ^ 58 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem vv_0_2 : vv 0 2 = (3967771488427117 : ℝ) / 2 ^ 60 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem vv_0_3 : vv 0 3 = (3852320736117303 : ℝ) / 2 ^ 65 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem vv_0_4 : vv 0 4 = (1348145640437193 : ℝ) / 2 ^ 64 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem vv_0_5 : vv 0 5 = (7537875734198971 : ℝ) / 2 ^ 69 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem vv_1_1 : vv 1 1 = (4788411437572887 : ℝ) / 2 ^ 60 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem vv_1_2 : vv 1 2 = (2850296498269711 : ℝ) / 2 ^ 61 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem vv_1_3 : vv 1 3 = (1593139295036031 : ℝ) / 2 ^ 64 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem vv_1_4 : vv 1 4 = (1002055771603285 : ℝ) / 2 ^ 64 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem vv_1_5 : vv 1 5 = (5040188210917477 : ℝ) / 2 ^ 69 := by
  rw [vv_stored]; exact stored_of (by decide +kernel)
private theorem dv_0_1 : dv 0 1 = (3136014883888987 : ℝ) / 2 ^ 91 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)
private theorem dv_0_2 : dv 0 2 = (5781274387348177 : ℝ) / 2 ^ 93 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)
private theorem dv_0_3 : dv 0 3 = (556376427830029 : ℝ) / 2 ^ 97 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)
private theorem dv_0_4 : dv 0 4 = (4531220831336971 : ℝ) / 2 ^ 100 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)
private theorem dv_0_5 : dv 0 5 = (4923007403396273 : ℝ) / 2 ^ 102 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)
private theorem dv_1_1 : dv 1 1 = (4645284947221313 : ℝ) / 2 ^ 92 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)
private theorem dv_1_2 : dv 1 2 = (8308785571846865 : ℝ) / 2 ^ 94 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)
private theorem dv_1_3 : dv 1 3 = (2257346733795467 : ℝ) / 2 ^ 98 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)
private theorem dv_1_4 : dv 1 4 = (7868397794922301 : ℝ) / 2 ^ 100 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)
private theorem dv_1_5 : dv 1 5 = (1190370697409319 : ℝ) / 2 ^ 100 := by
  rw [dv_stored]; exact stored_of (by decide +kernel)

theorem pair_shift : pairMove 0 < 0.00005562 ∧ pairMove 1 < 0.00004018 ∧
    pairTr 0 < 0.000014 ∧ pairTr 1 < 0.000014 := by
  have hS : pairS < 0 := by norm_num [pairS, scaled, LC, H0]
  simp only [pairMove, pairTr, pairCost, pairComp, abs_of_neg hS, vv_0_1, vv_0_2, vv_0_3, vv_0_4, vv_0_5, vv_1_1, vv_1_2, vv_1_3, vv_1_4, vv_1_5, dv_0_1, dv_0_2, dv_0_3, dv_0_4, dv_0_5, dv_1_1, dv_1_2, dv_1_3, dv_1_4, dv_1_5]
  norm_num [pairS, scaled, LC, H0, pairDelta, up]

#print axioms pair_shift

/-- hComp, the price test of side.py:norm_data (value 2.80677e-4). -/
theorem pair_comp : compCost < 0.000282 := by
  have hS : pairS < 0 := by norm_num [pairS, scaled, LC, H0]
  simp only [compCost, pairCost, nano, abs_of_neg hS, vv_0_1, dv_0_1, vv_0_3, dv_0_3]
  norm_num [pairS, scaled, LC, H0, up]

#print axioms pair_comp

end Karman.Wake
