import Karman.StreamCenter

namespace Karman.Wake
open Metric JetData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- At a scalar zero the corrected trials retain their original projections,
span the two null spaces and give the derivative by the mass pairing. -/
theorem stream_lines (A : StreamPencil E) (a b d : ℝ)
    (h : (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
      (∃ (r s : ℂ) (v w y z : E),
        (∀ t : ℂ, A.U t = r • A.u + t • v + t^2 • w) ∧ ‖v‖ + ‖w‖ < ‖r • A.u‖ ∧
        (∀ t : ℂ, A.Z t = s • A.z + t • y + t^2 • z) ∧ ‖y‖ + ‖z‖ < ‖s • A.z‖) ∧
      ∀ t ∈ closedBall (0:ℂ) 1,
        ‖A.op t A.u‖ ≤ 0.0128 ∧ ‖ContinuousLinearMap.adjoint (A.op t) A.z‖ ≤ 0.0054 ∧
        (∀ x y : E, (∀ p q : ℂ, ‖A.op t (p • x + q • y)‖ ≤ 0.090 * ‖p • x + q • y‖) →
          ¬ LinearIndependent ℂ ![x, y]) ∧
        (∀ K : E →L[ℂ] E, IsCompactOperator K →
          Function.Injective (A.op t + K) → Function.Surjective (A.op t + K)) ∧
        ‖A.op t (A.U t)‖ ≤ a ∧ ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ b ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - directLead*t‖ ≤ 0.00000037 + d)) (t : ℂ) (ht : t ∈ closedBall (0:ℂ) 1)
    (hj : A.scalar t = 0) :
    inner ℂ A.u (A.primal t) = inner ℂ A.u (A.U t) ∧
    inner ℂ A.z (A.dual (star t)) = inner ℂ A.z (A.Z (star t)) ∧
    (∀ x, A.op t x = 0 → ∃ a : ℂ, x = a • A.primal t) ∧
    (∀ y, (∀ x, inner ℂ y (A.op t x) = 0) → ∃ a : ℂ, y = a • A.dual (star t)) ∧
    deriv A.scalar t = inner ℂ (A.dual (star t)) (A.M (A.primal t)) := by
  obtain ⟨hun,hzn,⟨r,s,v,w,y,z,hU,hv,hZ,hy⟩,h⟩ := h
  obtain ⟨hu,hz,hg,hi,_⟩ := h t ht
  obtain ⟨g,hg⟩ := moment_gap (A.op t) 0.090 (by norm_num) hg
  have ht' : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall] using ht
  obtain ⟨hu',hru⟩ := trial_shape A.U A.u r v w hU hv t ht'
  obtain ⟨hz',hsz⟩ := trial_shape A.Z A.z s y z hZ hy (star t) (by simpa)
  have hplane (v : E) (huv : inner ℂ A.u v = 0) (hv : ‖v‖ = 1) :=
    plane_vector (A.op t) g 0.090 hg A.u v hun hv huv
  have hinj := (schur_ortho (A.op t) A.u A.z hzn hu hz hplane).2
  have honto := ortho_onto (A.op t) A.u A.z hun hzn hinj hi
  obtain ⟨huP,_,hzQ,_⟩ := corrected_pair_at A t g hun hzn hu hz hg hi
  rw [inner_sub_right, sub_eq_zero] at huP hzQ
  obtain ⟨hr,hl⟩ := stream_null A t g r s hun hzn hu hz hg hi hu' hz' hru hsz hj
  obtain ⟨_,ha,hk,hP,hQ,_,hq,_⟩ := stream_block A t g r s hun hzn hu hz hg hi hu' hz' hru hsz
  simp only [add_zero, star_zero, innerSL_apply_apply] at ha hq
  have line (L : E →L[ℂ] E) (u p : E) (hp : inner ℂ u p ≠ 0) (hLp : L p = 0)
      (hk : ∀ x, inner ℂ u x = 0 → L x = 0 → x = 0) (x : E) (hx : L x = 0) :
      ∃ a : ℂ, x = a • p := by
    refine ⟨inner ℂ u x / inner ℂ u p, sub_eq_zero.mp (hk _ ?_ ?_)⟩
    · rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hp, sub_self]
    · rw [map_sub, map_smul, hx, hLp, smul_zero, sub_self]
  refine ⟨huP.symm, hzQ.symm, line _ _ _ ha hr hk, ?_, stream_deriv A t hP hQ hr hl⟩
  have hann (q : E) (h : ∀ x, inner ℂ q (A.op t x) = 0) : (A.op t).adjoint q = 0 := by
    apply ext_inner_right ℂ
    intro x
    rw [(A.op t).adjoint_inner_left, h, inner_zero_left]
  have hdual := dual_onto _ _ _ hun hzn honto
  have hk' (y : E) (hy : inner ℂ A.z y = 0) (he : (A.op t).adjoint y = 0) : y = 0 := by
    exact (hdual 0 (by simp)).unique ⟨hy, by simp [he]⟩ (by simp)
  intro y hy
  exact line _ A.z _ (fun he => hq (inner_eq_zero_symm.mp he)) (hann _ hl) hk' y (hann y hy)

#print axioms stream_lines

end Karman.Wake
