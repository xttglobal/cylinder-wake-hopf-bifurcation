import Karman.StoredWords
import Karman.ModulusBounds

/-! Brackets of `poly` for evaluating hc, hf, hcDisc and hcTotal on the stored words. Only `poly` contains `modulus`; above it is bounded by
|re| + |im| (`modulus_le_crude`), below by dropping the coefficient (`modulus_pos`). The rest is exact. -/

noncomputable section
namespace Karman.Wake
open JetData

theorem modulus_le_crude (w : ℂ) : modulus w ≤ (10 ^ 20 * (|w.re| + |w.im|) + 1) / 10 ^ 20 := by
  unfold modulus
  gcongr
  exact (Int.floor_le _).trans (by gcongr; exact Complex.norm_le_abs_re_add_abs_im w)

def polyCrude (S D : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
    let coeff := if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 0 else
      (10 ^ 20 * (|(pairing k i j).re| + |(pairing k i j).im|) + 1) / 10 ^ 20
    let err := (rr k i * dv (1 - k) j + dr k i * (vv (1 - k) j + dv (1 - k) j) +
      0.00000001 * rr k i * vv (1 - k) j) * up + 1 / 10 ^ 135
    (coeff + err) * mon S D i * mon S D j

def polyErr (S D : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
    let err := (rr k i * dv (1 - k) j + dr k i * (vv (1 - k) j + dv (1 - k) j) +
      0.00000001 * rr k i * vv (1 - k) j) * up + 1 / 10 ^ 135
    err * mon S D i * mon S D j

theorem poly_le_crude {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) (k : ℕ) : poly S D k ≤ polyCrude S D k := by
  unfold poly polyCrude
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hi : 0 ≤ mon S D i := by unfold mon; positivity
  have hj : 0 ≤ mon S D j := by unfold mon; positivity
  dsimp only
  gcongr (?_ + _) * _ * _
  split_ifs
  · exact le_rfl
  · exact modulus_le_crude _

theorem polyErr_le {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) (k : ℕ) : polyErr S D k ≤ poly S D k := by
  unfold poly polyErr
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hi : 0 ≤ mon S D i := by unfold mon; positivity
  have hj : 0 ≤ mon S D j := by unfold mon; positivity
  dsimp only
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ?_) hi) hj
  split_ifs
  · exact le_rfl
  · exact (modulus_pos _).le

#print axioms poly_le_crude
#print axioms polyErr_le

end Karman.Wake

end
