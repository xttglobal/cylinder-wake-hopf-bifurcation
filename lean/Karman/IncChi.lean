import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- Gradient and Hessian bounds for the radial stream cutoff on the transition annulus. -/
theorem inc_chi (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ 2) :
    let s := -30*(r-1)^2*(2-r)^2
    let t := -60*(r-1)*(2-r)*(3-2*r)
    |s| ≤ 1.875 ∧ Real.sqrt (t^2+(s/r)^2) ≤ 6.325 := by
  intro s t
  let u := (3 - 2*r)^2
  have hu₀ : 0 ≤ u := sq_nonneg _
  have hu₁ : u ≤ 1 := by
    unfold u
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]
  have hs : |s| ≤ 1.875 := by
    rw [show s = -(15 / 8 * (1-u)^2) by unfold s u; ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
    linarith only [hu₀, mul_nonneg hu₀ (sub_nonneg.mpr hu₁)]
  have ht : t^2 ≤ 100 / 3 := by
    rw [show t^2 = 225 * (u * (1-u)^2) by unfold t u; ring]
    have h : 0 ≤ 4 / 3 - u := by linarith only [hu₁]
    linarith only [mul_nonneg (sq_nonneg (u - 1/3)) h]
  have hsr : (s/r)^2 ≤ 1.875^2 := by
    rw [div_pow]
    refine (div_le_self (sq_nonneg s) (one_le_pow₀ hr)).trans ?_
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  exact ⟨hs, (Real.sqrt_le_left (by norm_num)).mpr ((add_le_add ht hsr).trans (by norm_num))⟩

#print axioms inc_chi

end Karman.Wake
