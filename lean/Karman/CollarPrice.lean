import Karman.GaussOmitted

/-! # The separate analytic collar contribution in the omitted wake estimate -/

namespace Karman.Wake
open MeasureTheory Real Set

/-- The Schur cost fits the collar allowance using only coarse bounds on the roots. -/
theorem collar_price :
    0.00122 * √(0.59 * π / √2) * √(20 / (4 * 8.58)) +
      0.26 * 4.1e-8 * (2 * π * 1600) ^ ((1 : ℝ) / 3) < 0.0021 := by
  have hp : π ≤ 4 := pi_le_four
  have hs : 1 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have ha : √(0.59 * π / √2) ≤ 1.6 := by
    refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    calc
      0.59 * π / √2 ≤ 0.59 * 4 / 1 := by gcongr
      _ ≤ 1.6 ^ 2 := by norm_num
  have hb : √(20 / (4 * 8.58)) ≤ 1 :=
    sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc : (2 * π * 1600) ^ ((1 : ℝ) / 3) ≤ 24 := by
    rw [one_div, rpow_inv_le_iff_of_pos (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 3),
      Real.rpow_ofNat]
    calc
      2 * π * 1600 ≤ 2 * 4 * 1600 := by gcongr
      _ ≤ 24 ^ 3 := by norm_num
  calc
    0.00122 * √(0.59 * π / √2) * √(20 / (4 * 8.58)) +
        0.26 * 4.1e-8 * (2 * π * 1600) ^ ((1 : ℝ) / 3) ≤
      0.00122 * 1.6 * 1 + 0.26 * 4.1e-8 * 24 := by gcongr
    _ < 0.0021 := by norm_num

/-- Use the analytic collar contribution together with the three polar majorants. -/
theorem omitted_with_collar {l a b c d : ℝ} (hl : 23.44 ≤ l)
    (ha : a^3 ≤ ∫ r in Ioi (1599:ℝ), 2*π/r^2)
    (hb : b^3 ≤ ∫ r in Ioi (1599:ℝ), ∫ θ : ℝ, algCube l r θ)
    (hc : c^3 ≤ (∫ s in Ioi (0:ℝ), ∫ θ : ℝ, outerCube l (1600+s) θ) +
      (∫ r in Ioc (1599:ℝ) 1600, ∫ θ : ℝ, collarCube l r θ))
    (hd : d ≤ 0.00122 * √(0.59 * π / √2) * √(20 / (4 * 8.58)) +
      0.26 * 4.1e-8 * (2 * π * 1600) ^ ((1 : ℝ) / 3)) :
    d + 0.26 * (0.230 * a + 3.42 * b + 1.94 * c) < 0.06903 :=
  omitted_mean hl ha hb hc (hd.trans collar_price.le)

#print axioms collar_price
#print axioms omitted_with_collar

end Karman.Wake
