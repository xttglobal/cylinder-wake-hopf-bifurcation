import Karman.StreamBlock

namespace Karman.Wake

open ContinuousLinearMap (adjoint)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- At a zero of the scalar reduction, the corrected trial lies in the
kernel and the corrected test annihilates the whole range. -/
theorem stream_null
    (A : StreamPencil E) (t : ℂ) (g : E →L[ℂ] ℂ) (r s : ℂ)
    (hun : ‖A.u‖ = 1) (hzn : ‖A.z‖ = 1)
    (hu : ‖A.op t A.u‖ ≤ 0.0128) (hz : ‖adjoint (A.op t) A.z‖ ≤ 0.0054)
    (hg : ∀ x, g x = 0 → 0.090 * ‖x‖ ≤ ‖A.op t x‖)
    (hi : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (A.op t + K) → Function.Surjective (A.op t + K))
    (hU : AnalyticAt ℂ (fun x => A.U (t+x)) 0)
    (hZ : AnalyticAt ℂ (fun x => A.Z (star t+x)) 0)
    (hru : ‖A.U t - r • A.u‖ < ‖r • A.u‖)
    (hsz : ‖A.Z (star t) - s • A.z‖ < ‖s • A.z‖)
    (hj : A.scalar t = 0) :
    A.op t (A.primal t) = 0 ∧ ∀ v, inner ℂ (A.dual (star t)) (A.op t v) = 0 := by
  obtain ⟨_, ha, _, _, _, hzc, hq, c, he⟩ :=
    stream_block A t g r s hun hzn hu hz hg hi hU hZ hru hsz
  simp only [star_zero, add_zero, innerSL_apply_apply] at ha hzc hq he
  rw [StreamPencil.scalar, he, inner_smul_right] at hj
  have hp : A.op t (A.primal t) = 0 := by
    rw [he, (mul_eq_zero.mp hj).resolve_right hq, zero_smul]
  refine ⟨hp, fun v => ?_⟩
  have hv := hzc (v - (inner ℂ A.u v / inner ℂ A.u (A.primal t)) • A.primal t) (by
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ ha, sub_self])
  rwa [map_sub, map_smul, hp, smul_zero, sub_zero] at hv

#print axioms stream_null

end Karman.Wake
