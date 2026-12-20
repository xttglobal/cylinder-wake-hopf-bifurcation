import Karman.SchurComplement
import Karman.SchurPair

namespace Karman.Wake

/-- The two local residual estimates give the corrected pairing bounds on
the full parameter disc and at its centre, respectively. -/
theorem schur_disc {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (u z U Z X Y : E) (A t : ℂ)
    (ha : 0.0000167 < ‖A‖) (hn : ‖z‖ = 1)
    (hu : ‖L u‖ ≤ 0.0128) (hz : ‖ContinuousLinearMap.adjoint L z‖ ≤ 0.0054)
    (hg : ∀ v : E, inner ℂ u v = 0 → ‖v‖ = 1 →
      ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ 0.090 ≤ ‖L (a • u + b • v)‖)
    (hx : inner ℂ u X = 0) (hy : inner ℂ z Y = 0) (hc : ∃ c : ℂ, L (U - X) = c • z)
    (r s d : ℝ) (hd : ‖L U‖ ≤ r) (he : ‖ContinuousLinearMap.adjoint L Z‖ ≤ s)
    (hp : ‖inner ℂ Z (L U) - A*t‖ ≤ 0.00000037 + d)
    (h : (r = 0.000149 ∧ s = 0.000270 ∧ d = 0.00000079 ∨
          r = 0.000121 ∧ s = 0.000189 ∧ d = 0.00000037)) :
    ‖inner ℂ (Z - Y) (L (U - X)) - A*t‖ <
      (if d = 0.00000079 then 0.110 else 0.068) * ‖A‖ := by
  have hX := schur_correction_bound L u z hn hu hz hg X hx U hc
  have hY : inner ℂ Y (L (U - X)) = 0 := by
    obtain ⟨c, hc⟩ := hc
    rw [hc, inner_smul_right, inner_eq_zero_symm.mp hy, mul_zero]
  refine (schur_pair L U Z X Y (ContinuousLinearMap.adjoint L Z) _ A t 0.088 r s _
    (by norm_num) hX hd he (fun x => (L.adjoint_inner_left x Z).symm) hY rfl hp).trans_lt ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left ha.le ?_)
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  · split <;> norm_num

#print axioms schur_disc

end Karman.Wake
