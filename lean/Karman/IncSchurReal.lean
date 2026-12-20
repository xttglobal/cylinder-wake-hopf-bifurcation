import Karman.IncSchurTest
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Schur bound for the axial kernel of the incident field -/

open MeasureTheory

namespace Karman.Wake

noncomputable def axialK (t s : ℝ) : ℝ :=
  1 / (|t| ^ (0.25 : ℝ) * Real.sqrt |t - s| * |s| ^ (0.25 : ℝ))

/-- Choose a positive value at the exceptional point so the Schur weight is
strictly positive everywhere. -/
noncomputable def axialW (t : ℝ) : ℝ :=
  if t = 0 then 1 else 1 / |t| ^ (0.5 : ℝ)

/-- The row estimate for the powers one half and three quarters bounds the
quadratic form of the symmetric axial kernel with the same constant. -/
theorem inc_schur_real (μ : Measure ℝ) [SigmaFinite μ] (c : ℝ) (f : ℝ → ℝ)
    (hz : ∀ᵐ x ∂μ, x ≠ 0)
    (hi : Integrable (fun p : ℝ × ℝ => axialK p.1 p.2 * (f p.1)^2 * axialW p.2 / axialW p.1)
      (μ.prod μ))
    (hj : Integrable (fun p : ℝ × ℝ => axialK p.1 p.2 * f p.1 * f p.2) (μ.prod μ))
    (hk : ∀ᵐ x ∂μ, (∫ y, 1 / (Real.sqrt |x - y| * |y| ^ (0.75 : ℝ)) ∂μ) ≤
      c / |x| ^ (0.25 : ℝ))
    (hf : Integrable (fun x => f x ^ 2) μ) :
    (∫ p : ℝ × ℝ, axialK p.1 p.2 * f p.1 * f p.2 ∂μ.prod μ) ≤ c * ∫ x, f x ^ 2 ∂μ := by
  refine inc_schur_test μ f axialW axialK c ?_ ?_ ?_ hi hj ?_ hf
  · intro x
    unfold axialW
    split
    · exact zero_lt_one
    · next hx => exact one_div_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hx) _)
  · intro x y
    unfold axialK
    positivity
  · intro x y
    rw [axialK, axialK, abs_sub_comm x y]
    congr 1
    ac_rfl
  filter_upwards [hz, hk] with x hx hrow
  calc
    _ = (1 / |x| ^ (0.25 : ℝ)) * ∫ y, 1 / (Real.sqrt |x - y| * |y| ^ (0.75 : ℝ)) ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      rw [axialK, axialW, if_neg hy, div_mul_div_comm, div_mul_div_comm,
        mul_assoc (_ * _), ← Real.rpow_add (abs_pos.mpr hy),
        show (0.25 : ℝ) + 0.5 = 0.75 by norm_num, mul_assoc]
    _ ≤ (1 / |x| ^ (0.25 : ℝ)) * (c / |x| ^ (0.25 : ℝ)) :=
      mul_le_mul_of_nonneg_left hrow (by positivity)
    _ = c * axialW x := by
      rw [axialW, if_neg hx, div_mul_div_comm, one_mul, ← Real.rpow_add (abs_pos.mpr hx),
        show (0.25 : ℝ) + 0.25 = 0.5 by norm_num, ← mul_div_assoc, mul_one]

#print axioms inc_schur_real

end Karman.Wake
