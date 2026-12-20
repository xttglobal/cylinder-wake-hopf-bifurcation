import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The signed transverse change of variable on the downstream half-line. -/

namespace Karman.Wake

/-- The Jacobian of the transverse substitution, including at the wake axis. -/
theorem inc_jac_deriv (l t y : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) :
    HasDerivAt (fun z : ℝ => 2*z * Real.sqrt (l*t+z^2)/l)
      (2*(l*t+2*y^2)/(l*Real.sqrt (l*t+y^2))) y := by
  have hl₀ : 0 < l := by linarith
  have ht₀ : 0 < t := by linarith
  have hp : 0 < l*t+y^2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have hd := (((hasDerivAt_id' y).fun_pow 2).const_add (l*t)).sqrt hp.ne'
  convert! (((hasDerivAt_id' y).const_mul 2).fun_mul hd).div_const l using 1
  norm_num
  field_simp
  nlinarith only [Real.sq_sqrt hp.le]

/-- The positive Jacobian gives injectivity, and symmetric endpoints bracket every target. -/
theorem inc_jac_map (l t : ℝ) (hl : 23.44 ≤ l) (ht : 1600 ≤ t) :
    Function.Bijective (fun z : ℝ => 2*z * Real.sqrt (l*t+z^2)/l) := by
  have hl₀ : 0 < l := by linarith
  have ht₀ : 0 < t := by linarith
  let f := fun z : ℝ => 2*z * Real.sqrt (l*t+z^2)/l
  have hm : StrictMono f := by
    apply strictMono_of_deriv_pos
    intro y
    unfold f
    rw [(inc_jac_deriv l t y hl ht).deriv]
    positivity
  refine ⟨hm.injective, ?_⟩
  intro x
  let b := l * (|x|+1)
  have hb : 0 ≤ b := by unfold b; positivity
  have hs : 1 ≤ Real.sqrt (l*t+b^2) := by
    apply Real.one_le_sqrt.mpr
    exact (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ l)
      (by linarith : 1 ≤ t)).trans (le_add_of_nonneg_right (sq_nonneg b))
  have hbound : |x| ≤ f b := by
    calc
      |x| ≤ 2 * (|x|+1) := by linarith [abs_nonneg x]
      _ ≤ 2 * (|x|+1) * Real.sqrt (l*t+b^2) := le_mul_of_one_le_right (by positivity) hs
      _ = f b := by unfold f b; field_simp
  have hodd : f (-b) = -f b := by simp only [f, neg_sq, mul_neg, neg_mul, neg_div]
  have hx : x ∈ Set.Icc (f (-b)) (f b) := by
    rw [hodd]
    exact ⟨(neg_le_neg hbound).trans (neg_abs_le x), (le_abs_self x).trans hbound⟩
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y =>
    (inc_jac_deriv l t y hl ht).continuousAt
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc (neg_le_self hb) hc.continuousOn hx
  exact ⟨y, hy⟩

#print axioms inc_jac_deriv
#print axioms inc_jac_map

end Karman.Wake
