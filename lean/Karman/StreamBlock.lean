import Karman.CorrectedNear
import Karman.ProjectedBlock
import Karman.ProjectedScalar
import Karman.StreamTranslate
import Karman.SchurMode

namespace Karman.Wake
open ContinuousLinearMap (adjoint)
open Filter MeasureTheory
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Construct the local Schur block at any centre where the hyperplane
gap and the two trial comparisons hold. -/
theorem stream_block
    (A : StreamPencil E) (t : ℂ) (g : E →L[ℂ] ℂ) (r s : ℂ)
    (hun : ‖A.u‖ = 1) (hzn : ‖A.z‖ = 1)
    (hu : ‖A.op t A.u‖ ≤ 0.0128) (hz : ‖adjoint (A.op t) A.z‖ ≤ 0.0054)
    (hg : ∀ x, g x = 0 → 0.090 * ‖x‖ ≤ ‖A.op t x‖)
    (hi : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (A.op t + K) → Function.Surjective (A.op t + K))
    (hU : AnalyticAt ℂ (fun x => A.U (t+x)) 0)
    (hZ : AnalyticAt ℂ (fun x => A.Z (star t+x)) 0)
    (hru : ‖A.U t - r • A.u‖ < ‖r • A.u‖)
    (hsz : ‖A.Z (star t) - s • A.z‖ < ‖s • A.z‖) :
    let P := fun x => A.primal (t+x)
    let Q := fun x => innerSL ℂ (A.dual (star t + star x))
    DifferentiableAt ℂ A.scalar t ∧ inner ℂ A.u (P 0) ≠ 0 ∧
    (∀ x, inner ℂ A.u x = 0 → A.op t x = 0 → x = 0) ∧
    DifferentiableAt ℂ P 0 ∧ DifferentiableAt ℂ Q 0 ∧
    (∀ x, inner ℂ A.u x = 0 → Q 0 (A.op t x) = 0) ∧
    Q 0 A.z ≠ 0 ∧ (∃ c : ℂ, A.op t (P 0) = c • A.z) := by
  let U := fun x => A.U (t+x)
  let Z := fun x => A.Z (star t+x)
  let P := fun x => A.primal (t+x)
  let Q := fun x => A.dual (star t+x)
  have hinj := (schur_ortho (A.op t) A.u A.z hzn hu hz
    (fun v huv hv => plane_vector _ g _ hg A.u v hun hv huv)).2
  have honto := ortho_onto _ _ _ hun hzn hinj hi
  obtain ⟨hp,hq⟩ := stream_near_translate A t
    (corrected_near (A.op t) A.M A.u A.z U hU hzn honto)
    (corrected_near (adjoint (A.op t)) (adjoint A.M) A.z A.u Z hZ hun
      (dual_onto _ _ _ hun hzn honto))
  obtain ⟨ha,hk,hP,hQ,hzc,hq',hline⟩ := projected_block (A.op t) A.M A.u A.z U Z P Q
    g r s hun hzn hu hz hg hi hU hZ (by simpa [U] using hru) (by simpa [Z] using hsz) hp hq
  have hd := projected_scalar (A.op t) A.M P (fun x => innerSL ℂ (Q (star x)))
    A.scalar t hP hQ (stream_translate A t)
  refine ⟨hd,ha,hk,hP,hQ,?_,?_,hline⟩
  · simpa only [star_zero, innerSL_apply_apply] using hzc
  · simpa only [star_zero, innerSL_apply_apply] using hq'

/-- Algebraic simplicity for the strong equation from a scalar simple
zero and the maps between the two graph formulations. -/
theorem stream_simple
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
    (hj₀ : A.scalar t = 0) (hd : deriv A.scalar t ≠ 0)
    {l : ℝ} {u : Jet ℝ} {mu : ℂ} (V : Jet ℂ → E)
    (hs : ∀ x, A.op t x = 0 → ∃ v, Shifted l u mu v 0 ∧ V v = x)
    (h0 : ∀ v, Z v → v.u =ᵐ[dx] 0 → V v = 0)
    (hgraph : ∀ v, Shifted l u mu v 0 → A.op t (V v) = 0)
    (he : ∀ v w, Z v → Z w → ∀ c : ℂ, V w = c • V v → w.u =ᵐ[dx] c • v.u)
    (hjordan : ∀ v w, Shifted l u mu v 0 → Shifted l u mu w v.u →
      ∃ a : ℂ, a ≠ 0 ∧ A.op t (V w) = a • A.M (V v)) : Simple l u mu := by
  obtain ⟨_,ha,hk,hP,hQ,hzc,hq,hline⟩ := stream_block A t g r s hun hzn hu hz hg hi hU hZ hru hsz
  exact schur_mode (A.op t) A.M (fun x => A.primal (t+x))
    (fun x => innerSL ℂ (A.dual (star t + star x))) (innerSL ℂ A.u)
    ha hk hP hQ hzc A.z hq hline A.scalar t (stream_translate A t) hj₀ hd V hs h0 hgraph he hjordan

#print axioms stream_block
#print axioms stream_simple
end Karman.Wake
