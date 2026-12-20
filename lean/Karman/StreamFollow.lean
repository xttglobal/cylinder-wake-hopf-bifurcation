import Karman.StreamSelection
import Karman.FrozenRoot

namespace Karman.Wake
open Metric Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The contribution of the moving steady correction to the derivative of the pencil. -/
noncomputable def movement (P : ℝ → StreamPencil E) (F : ℝ → ℂ → StreamPencil E) (l : ℝ) :=
  deriv (fun s => (P s).L) l - deriv (fun z => (F l z).L) (l:ℂ)

/-- Use the root estimate on each pencil to identify the zero of a locally
frozen complementary block. This works at both real and complex base points. -/
theorem stream_follow {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedSpace 𝕜 E] [IsScalarTower 𝕜 ℂ E]
    (P : 𝕜 → StreamPencil E) (l : 𝕜) (a b d : ℝ) (hA : 0.0000167 < ‖directLead‖)
    (hnum : a = 0.000149 ∧ b = 0.000270 ∧ d = 0.00000079 ∨
          a = 0.000121 ∧ b = 0.000189 ∧ d = 0.00000037)
    (h : ∀ᶠ s in 𝓝 l, let A := P s
      (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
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
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - directLead*t‖ ≤ 0.00000037 + d))
    (hl : ContDiffAt 𝕜 1 (fun s => (P s).L) l)
    (hM : ∀ s, (P s).M = (P l).M) :
    let A := P l
    let t := selected A.scalar
    HasDerivAt (fun s => selected (P s).scalar)
      (-(inner ℂ (A.dual (star t)) (deriv (fun s => (P s).L) l (A.primal t))) /
        deriv A.scalar t) l ∧ ‖t‖ ≤ 0.110 ∧ A.scalar t = 0 := by
  intro A t
  have info : ∀ᶠ s in 𝓝 l, ‖selected (P s).scalar‖ < 0.110 ∧
      (P s).scalar (selected (P s).scalar) = 0 ∧
      deriv (P s).scalar (selected (P s).scalar) ≠ 0 ∧
      ∀ z : ℂ, ‖z‖ < 1 → (∃ v : E, v ≠ 0 ∧ (P s).op z v = 0) →
        selected (P s).scalar = z := by
    filter_upwards [h] with s hs
    have hb := stream_band (P s) a b d hA hnum hs
    have hnum' : (if d = 0.00000079 then (0.110:ℝ) else 0.068) ≤ 0.110 := by
      split <;> norm_num
    obtain ⟨hr,hz,hd,hu⟩ := frozen_root (j := (P s).scalar) hA
      (fun z ht => (hb z ht).1.differentiableWithinAt)
      (fun z ht => (hb z ht).2.1.trans_le (mul_le_mul_of_nonneg_right hnum' (norm_nonneg _)))
    refine ⟨hr,hz,hd,fun z hzz hk => hu z hzz ?_⟩
    exact (stream_center (P s) a b d hs z (mem_closedBall_zero_iff.mpr hzz.le)).1 hk
  obtain ⟨hr,hz,hd,_⟩ := info.self_of_nhds
  have ht : ‖t‖ < 1 := hr.trans (by norm_num)
  have hc := stream_center A a b d h.self_of_nhds t (mem_closedBall_zero_iff.mpr ht.le)
  exact ⟨stream_selection P l hl hM (info.mono fun _ hs => hs.2.2.2) ht hd
    (hc.2.2.2 hz).1, hr.le, hz⟩

#print axioms stream_follow
end Karman.Wake
