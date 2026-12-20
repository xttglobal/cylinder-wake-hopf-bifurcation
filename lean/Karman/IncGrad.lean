import Karman.IncChi
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- In the gradient of the stream lift, the two mixed terms each cost
`d * U`, and the Hessian of the cutoff acts on a stream of norm at most `2 * U`. -/
theorem inc_grad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a c u v w z : E) (U V p d e : ℝ)
    (hu : 0 ≤ U) (hp : 0 ≤ p) (hp' : p ≤ 2*U)
    (hd : d ≤ 1.875) (he : e ≤ 6.325)
    (ha : ‖a‖ ≤ V) (hc : c = u+v+w+z)
    (h₁ : ‖u‖ ≤ ‖a‖) (h₂ : ‖v‖ ≤ d*U) (h₃ : ‖w‖ ≤ d*U) (h₄ : ‖z‖ ≤ e*p)
    (hU : U < 2.5e-7) (hV : V < 3.2e-7) :
    ‖a‖ ≤ 0.00000032 ∧ ‖c‖ ≤ 0.00000032 + 16.4*0.00000025 := by
  have hA : ‖a‖ ≤ 0.00000032 := ha.trans (hV.le.trans (by norm_num))
  have hD := mul_le_mul hd hU.le hu (by norm_num)
  have hP := hp'.trans (mul_le_mul_of_nonneg_left hU.le (by norm_num))
  have hE := mul_le_mul he hP hp (by norm_num)
  refine ⟨hA, ?_⟩
  rw [hc]
  calc
    ‖u+v+w+z‖ ≤ 0.00000032 + 1.875*2.5e-7 + 1.875*2.5e-7 + 6.325*(2*2.5e-7) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (h₄.trans hE))
      refine (norm_add_le _ _).trans (add_le_add ?_ (h₃.trans hD))
      exact (norm_add_le _ _).trans (add_le_add (h₁.trans hA) (h₂.trans hD))
    _ = 0.00000032 + 16.4*0.00000025 := by norm_num

/-- Pass the pointwise radial estimates to the two cutoff suprema. -/
theorem inc_grad_sup (d e : ℝ)
    (h : ∀ D F : ℝ, (∀ r : ℝ, 1 ≤ r → r ≤ 2 →
      let s := -30*(r-1)^2*(2-r)^2
      let t := -60*(r-1)*(2-r)*(3-2*r)
      |s| ≤ D ∧ Real.sqrt (t^2+(s/r)^2) ≤ F) → d ≤ D ∧ e ≤ F) :
    d ≤ 1.875 ∧ e ≤ 6.325 :=
  h 1.875 6.325 inc_chi

#print axioms inc_grad
#print axioms inc_grad_sup

end Karman.Wake
