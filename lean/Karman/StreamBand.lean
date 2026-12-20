import Karman.StreamNull
import Karman.StreamEstimate
import Karman.MomentGap
import Karman.TrialShape

namespace Karman.Wake
open Metric MeasureTheory JetData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def movingScalar (A : ℝ → StreamPencil E) (l : ℝ) := (A l).scalar

noncomputable def frozenScalar (F : ℝ → ℂ → StreamPencil E) (l : ℝ) (z : ℂ) := (F l z).scalar

/-- One set of trial comparisons suffices both for locating the zero and
for transferring its multiplicity to the physical problem. -/
theorem stream_band (A : StreamPencil E) (a b d : ℝ) (ha : 0.0000167 < ‖directLead‖)
    (hnum : (a = 0.000149 ∧ b = 0.000270 ∧ d = 0.00000079 ∨
          a = 0.000121 ∧ b = 0.000189 ∧ d = 0.00000037))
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
    DifferentiableAt ℂ A.scalar t ∧
    ‖A.scalar t - directLead*t‖ < (if d = 0.00000079 then 0.110 else 0.068)*‖directLead‖ ∧
    (A.scalar t = 0 → A.op t (A.primal t) = 0 ∧ ∀ v, inner ℂ (A.dual (star t)) (A.op t v) = 0) ∧
    (∀ (B : ℂ) (k : ℕ) (S D G : ℝ), 0.0000167 < ‖B‖ →
      ‖A.op t (A.U t)‖ ≤ direct S D G →
      ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ JetData.adjoint S D G →
      ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - B*t‖ ≤ poly S D k + flow S D G →
      ‖A.scalar t - B*t‖ ≤
        ((poly S D k + flow S D G + direct S D G * JetData.adjoint S D G / 0.088) / 0.0000167) * ‖B‖) ∧
    (A.scalar t = 0 → deriv A.scalar t ≠ 0 → ∀ {l : ℝ} {u : Jet ℝ} {mu : ℂ} (V : Jet ℂ → E),
      (∀ x, A.op t x = 0 → ∃ v, Shifted l u mu v 0 ∧ V v = x) →
      (∀ v, Z v → v.u =ᵐ[dx] 0 → V v = 0) →
      (∀ v, Shifted l u mu v 0 → A.op t (V v) = 0) →
      (∀ v w, Z v → Z w → ∀ c : ℂ, V w = c • V v → w.u =ᵐ[dx] c • v.u) →
      (∀ v w, Shifted l u mu v 0 → Shifted l u mu w v.u →
        ∃ a : ℂ, a ≠ 0 ∧ A.op t (V w) = a • A.M (V v)) → Simple l u mu) := by
  obtain ⟨hun,hzn,⟨r,s,v,w,y,z,hU,hv,hZ,hy⟩,h⟩ := h
  obtain ⟨hu,hz,hg,hi,hd,he,hp⟩ := h t ht
  obtain ⟨g,hg⟩ := moment_gap (A.op t) 0.090 (by norm_num) hg
  have ht' : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall] using ht
  obtain ⟨hu',hru⟩ := trial_shape A.U A.u r v w hU hv t ht'
  obtain ⟨hz',hsz⟩ := trial_shape A.Z A.z s y z hZ hy (star t) (by simpa)
  exact ⟨(stream_block A t g r s hun hzn hu hz hg hi hu' hz' hru hsz).1,
    stream_disc A t g hun hzn hu hz hg hi ha a b d hd he hp hnum,
    stream_null A t g r s hun hzn hu hz hg hi hu' hz' hru hsz,
    stream_restrict A t g hun hzn hu hz hg hi,
    fun hj hd {_ _ _} => stream_simple A t g r s hun hzn hu hz hg hi hu' hz' hru hsz hj hd⟩

#print axioms stream_band

end Karman.Wake
