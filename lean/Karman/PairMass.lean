import Karman.StreamLines
import Karman.ModeWeight

namespace Karman.Wake

/-- The derivative of the normalized scalar at the crossing is the mass
pairing. Cauchy's estimate transfers the uniform error of the fitted scalar
to its derivative on the disc about the crossing. -/
theorem pair_mass {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : StreamPencil E)
    (ι : E →ₗ[ℂ] H) (t : ℂ) (B : ℂ → ℂ) (e : ℝ)
    (hM : ∀ x y, inner ℂ y (A.M x) = (T0 : ℂ) * inner ℂ (ι y) (ι x))
    (hd : deriv A.scalar t = inner ℂ (A.dual (star t)) (A.M (A.primal t)))
    (hj : DifferentiableOn ℂ A.scalar (Metric.closedBall 0 1)) (ht : ‖t‖ < 0.00402)
    (hB : DifferentiableOn ℂ B (Metric.closedBall 0 1))
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖A.scalar z / T0 - B z‖ ≤ e)
    (hc : ‖deriv B t - (⟨0.01336003,0.00066265⟩ : ℂ)‖ +
      e / (1 - 0.00402) < 0.000078) :
    ‖inner ℂ (ι (A.dual (star t))) (ι (A.primal t)) -
      (⟨0.01336003,0.00066265⟩ : ℂ)‖ ≤ 0.000078 := by
  have hT : 0 < T0 := by
    rw [T0, Rat.cast_pos]
    decide +kernel
  have hr : (0 : ℝ) < 1 - 0.00402 := by norm_num
  have hs : Metric.closedBall t (1 - 0.00402) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    apply Metric.closedBall_subset_closedBall'
    rw [dist_zero_right]
    exact (add_le_add le_rfl ht.le).trans (sub_add_cancel 1 _).le
  have hjt := (hj.mono hs).differentiableAt (Metric.closedBall_mem_nhds _ hr)
  have hBt := (hB.mono hs).differentiableAt (Metric.closedBall_mem_nhds _ hr)
  have hder : HasDerivAt ((fun z => A.scalar z / T0) - B)
      (deriv A.scalar t / T0 - deriv B t) t :=
    (hjt.hasDerivAt.div_const (T0 : ℂ)).sub hBt.hasDerivAt
  have herr := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (((hj.div_const (T0 : ℂ)).sub hB).diffContOnCl_ball hs)
    (fun z hz => he z (hs (Metric.sphere_subset_closedBall hz)))
  rw [hder.deriv, hd, hM, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hT.ne')] at herr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (deriv B t) _).trans ?_
  rw [add_comm]
  exact (add_le_add le_rfl herr).trans hc.le

#print axioms pair_mass

end Karman.Wake
