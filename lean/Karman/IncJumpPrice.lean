import Karman.IncJumpInt

open Real MeasureTheory Set

namespace Karman.Wake

/-- Integrate the two jump bounds at the cutoff and add the high-frequency cost. -/
theorem inc_jump_price (D u : ℝ) (hD : 0 ≤ D) (f : ℝ → ℝ)
    (hu : u^2 ≤ ((∫ y in Ioc (0:ℝ) (6/1600), f y) + (∫ y in Ioc (6/1600:ℝ) 1, f y)) / π + (0.052*D)^2)
    (hf : ∀ y ∈ Ioc (0:ℝ) 1, 0 ≤ f y ∧ f y ≤ (1.62*D)^2/40 *
      ((1-1/(1+(y/(6/1600))^2))^2/y)) :
    u ≤ D * Real.sqrt (1.62^2 * (0.25+Real.log (1600/6)) / (π*40) + 0.052^2) := by
  let a : ℝ := 6/1600
  let C := (1.62*D)^2/40
  have ha : 0 < a := by norm_num [a]
  have ha' : a < 1 := by norm_num [a]
  have bound (s : Set ℝ) (g : ℝ → ℝ) (hs : s ⊆ Ioc 0 1) (hi : IntegrableOn g s)
      (hg : ∀ y ∈ s, min ((y/a)^4/y) (1/y) ≤ g y) :
      (∫ y in s, f y) ≤ C * ∫ y in s, g y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_of_nonneg (fun y hy => (hf y (hs hy)).1) ?_ (hi.const_mul C)
    intro y hy
    refine (hf y (hs hy)).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (inc_jump_cut a y ha (hs hy).1).trans (hg y hy)
  have low : IntegrableOn (fun y => (y/a)^4/y) (Ioc 0 a) := by
    have hc : Continuous (fun y : ℝ => y^3/a^4) := (continuous_id.pow 3).div_const _
    refine hc.integrableOn_Ioc.congr_fun ?_ measurableSet_Ioc
    intro y hy
    dsimp only
    rw [div_pow y a 4, div_right_comm (y^4), show y^4 = y^3 * y from pow_succ y 3,
      mul_div_cancel_right₀ _ hy.1.ne']
  have high : IntegrableOn (fun y => 1/y) (Ioc a 1) := by
    have hc : ContinuousOn (fun y : ℝ => 1/y) (Icc a 1) :=
      continuousOn_const.div continuousOn_id (fun _ hy => (ha.trans_le hy.1).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum : (∫ y in Ioc 0 a, f y) + (∫ y in Ioc a 1, f y) ≤ C * (1/4 + Real.log (1/a)) := by
    rw [← inc_jump_int a ha ha', mul_add]
    exact add_le_add
      (bound _ _ (Ioc_subset_Ioc_right ha'.le) low (fun _ _ => min_le_left _ _))
      (bound _ _ (Ioc_subset_Ioc_left ha.le) high (fun _ _ => min_le_right _ _))
  rw [← Real.sqrt_sq hD, ← Real.sqrt_mul (sq_nonneg D)]
  apply Real.le_sqrt_of_sq_le
  refine hu.trans ((add_le_add (div_le_div_of_nonneg_right hsum Real.pi_pos.le) le_rfl).trans_eq ?_)
  rw [show 1/a = 1600/6 by norm_num [a], div_mul_eq_div_div]
  unfold C
  ring

#print axioms inc_jump_price

end Karman.Wake
