import Karman.StreamBand
import Karman.LocalPair
import Karman.LocalNull
import Karman.StreamDeriv
import Karman.BackScalar
import Karman.NullAdjust

namespace Karman.Wake
open Metric JetData Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Freeze the two projections at the point of differentiation. The
auxiliary scalar is defined on operators, and a zero nearby forces a
nontrivial kernel independent of the choice of trial coordinates. -/
theorem stream_center (A : StreamPencil E) (a b d : ℝ)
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
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - directLead*t‖ ≤ 0.00000037 + d)) (t : ℂ) (ht : t ∈ closedBall (0:ℂ) 1) :
    ((∃ x : E, x ≠ 0 ∧ A.op t x = 0) → A.scalar t = 0) ∧
    0.088 * ‖A.U t - A.primal t‖ ≤ ‖A.op t (A.U t)‖ ∧
    0.088 * ‖A.Z (star t) - A.dual (star t)‖ ≤ ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ∧
    (A.scalar t = 0 →
      (∃ (R : (E →L[ℂ] E) → ℂ) (D : (E →L[ℂ] E) →L[ℂ] ℂ),
      R (A.op t) = 0 ∧ (∀ᶠ T in 𝓝 (A.op t), R T = 0 → ∃ x : E, x ≠ 0 ∧ T x = 0) ∧
      HasStrictFDerivAt R D (A.op t) ∧ D A.M = deriv A.scalar t ∧
      ∀ M, D M = inner ℂ (A.dual (star t)) (M (A.primal t))) ∧
      ∀ Z : E, ∃ Q : E, (∀ x, inner ℂ Q (A.op t x) = 0) ∧ inner ℂ A.z (Z - Q) = 0 ∧
        0.088 * ‖Q - Z‖ ≤ ‖ContinuousLinearMap.adjoint (A.op t) Z‖) := by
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
  obtain ⟨_,_,_,_,hX,hY⟩ := corrected_pair_at A t g hun hzn hu hz hg hi
  refine ⟨back_scalar A t hzn honto, hX, hY, fun hj => ?_⟩
  obtain ⟨hr,hl⟩ := stream_null A t g r s hun hzn hu hz hg hi hu' hz' hru hsz hj
  obtain ⟨_,ha,_,hP,hQ,_,hq,_⟩ := stream_block A t g r s hun hzn hu hz hg hi hu' hz' hru hsz
  simp only [add_zero,star_zero,innerSL_apply_apply] at ha hq
  obtain ⟨D,hD,he⟩ := local_pair (A.op t) A.u A.z (A.U t) (A.dual (star t)) hzn honto hl
  have hm := stream_deriv A t hP hQ hr hl
  exact ⟨⟨_,D,hj,local_null _ _ _ _ _ hzn honto ha hq,hD,(he A.M).trans hm.symm,he⟩,
    fun Z => null_adjust _ _ _ _ Z hun hzn honto
      (schur_complement _ _ _ hzn hu hz hplane) hr ha⟩

#print axioms stream_center
end Karman.Wake
