import Karman.StreamFollow
import Karman.FrozenFamily

namespace Karman.Wake
open Metric Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def motionPair (P : ℝ → StreamPencil E) (F : ℝ → ℂ → StreamPencil E) (l : ℝ) :=
  let A := P l
  let t := selected A.scalar
  inner ℂ (A.dual (star t)) (movement P F l (A.primal t))

/-- Differentiate in the two parameters and subtract only the horizontal
derivatives. The real and complex vertical derivatives coincide at the centre. -/
theorem stream_compare (P : ℝ → StreamPencil E) (F : ℝ → ℂ → StreamPencil E)
    (l : ℝ) (hA : 0.0000167 < ‖directLead‖)
    (hr : ∀ᶠ s in 𝓝 l, let A := P s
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
        ‖A.op t (A.U t)‖ ≤ 0.000121 ∧ ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ 0.000189 ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - directLead*t‖ ≤ 0.00000037 + 0.00000037))
    (hf : ∀ᶠ s in 𝓝ˢ (closedBall (l:ℂ) 0.014), let A := F l s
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
        ‖A.op t (A.U t)‖ ≤ 0.000149 ∧ ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ 0.000270 ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - directLead*t‖ ≤ 0.00000037 + 0.00000079))
    (h0 : F l l = P l)
    (hP : ContDiffAt ℝ 1 (fun s => (P s).L) l)
    (hp : ∀ s, (P s).M = (P l).M)
    (hF : ∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (fun s => (F l s).L) z)
    (hm : ∀ s, (F l s).M = (P l).M) :
    let j := movingScalar P
    let f := frozenScalar F
    let u := frozenSelection (f l)
    ∃ c : ℂ, HasDerivAt (fun x => selected (j x))
        (-(c + motionPair P F l) / deriv (j l) (selected (j l))) l ∧
      u l = selected (j l) ∧ HasDerivAt u (-c / deriv (j l) (selected (j l))) (l:ℂ) ∧
      DifferentiableOn ℂ u (closedBall (l:ℂ) 0.014) ∧
      ∀ z ∈ closedBall (l:ℂ) 0.014, ‖u z‖ ≤ 0.110 ∧ f l z (u z) = 0 := by
  intro j f u
  have hr' := stream_follow P l 0.000121 0.000189 0.00000037 hA
    (Or.inr ⟨rfl,rfl,rfl⟩) hr hP hp
  have hf' (z : ℂ) (hz : z ∈ closedBall (l:ℂ) 0.014) :=
    stream_follow (F l) z 0.000149 0.000270 0.00000079 hA (Or.inl ⟨rfl,rfl,rfl⟩)
      (hf.filter_mono (nhds_le_nhdsSet hz)) (hF z hz) (fun s => (hm s).trans (hm z).symm)
  have hder := (hf' l (mem_closedBall_self (by norm_num))).1
  rw [h0] at hder
  let A := P l
  let t := selected A.scalar
  let c := inner ℂ (A.dual (star t)) (deriv (fun s => (F l s).L) (l:ℂ) (A.primal t))
  refine ⟨c,?_,?_,hder,fun z hz => (hf' z hz).1.differentiableAt.differentiableWithinAt,
    fun z hz => (hf' z hz).2⟩
  · have eq : c + motionPair P F l =
        inner ℂ (A.dual (star t)) (deriv (fun s => (P s).L) l (A.primal t)) := by
      simp only [c, t, A, motionPair, movement, ContinuousLinearMap.sub_apply, inner_sub_right]
      abel
    rw [eq]
    exact hr'.1
  · exact congrArg (fun K : StreamPencil E => selected K.scalar) h0

#print axioms stream_compare
end Karman.Wake
