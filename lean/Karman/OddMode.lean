import Karman.StreamNull
import Karman.StreamEstimate
import Karman.MomentGap
import Karman.TrialShape

namespace Karman.Wake

open MeasureTheory
open ContinuousLinearMap (adjoint)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A trivial odd kernel lets the even Schur generator determine every homogeneous
mode. Only the two components together need to determine velocities on the full domain. -/
theorem odd_mode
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
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Y : Jet ℂ → F) (Q : F →L[ℂ] F)
    (hQ : ∀ x, Q x = 0 → x = 0) (hY : ∀ v, Shifted l u mu v 0 → Q (Y v) = 0)
    (hs : ∀ x, A.op t x = 0 → ∃ v, Shifted l u mu v 0 ∧ V v = x)
    (h0 : ∀ v, Z v → v.u =ᵐ[dx] 0 → V v = 0)
    (hgraph : ∀ v, Shifted l u mu v 0 → A.op t (V v) = 0)
    (he : ∀ v w, Z v → Z w → ∀ c : ℂ, V w = c • V v → Y w = c • Y v →
      w.u =ᵐ[dx] c • v.u)
    (hjordan : ∀ v w, Shifted l u mu v 0 → Shifted l u mu w v.u →
      ∃ a : ℂ, a ≠ 0 ∧ A.op t (V w) = a • A.M (V v)) : Simple l u mu := by
  obtain ⟨_,ha,hk,hP,hD,hzc,hq,hline⟩ := stream_block A t g r s hun hzn hu hz hg hi hU hZ hru hsz
  have hd₀ : deriv (fun x => A.scalar (t + x)) 0 ≠ 0 := by
    rwa [deriv_comp_const_add, add_zero]
  have hweak := block_root_of_simple_zero (A.op t) A.M (fun x => A.primal (t + x))
    (fun x => innerSL ℂ (A.dual (star t + star x))) (innerSL ℂ A.u)
    ha hk hP hD hzc A.z hq hline (fun x => A.scalar (t + x)) (stream_translate A t)
    (by rwa [add_zero]) hd₀
  simp only [add_zero] at hweak
  have hL := (stream_null A t g r s hun hzn hu hz hg hi hU hZ hru hsz hj₀).1
  obtain ⟨v,hv,hvp⟩ := hs _ hL
  refine ⟨v,hv,?_,?_,?_⟩
  · intro hzero
    exact hweak.1 (hvp.symm.trans (h0 v hv.1 hzero))
  · intro w hw
    obtain ⟨c,hcw⟩ := hweak.2.1 (V w) (hgraph w hw)
    refine ⟨c, he v w hv.1 hw.1 c (by rwa [hvp]) ?_⟩
    rw [hQ _ (hY w hw), hQ _ (hY v hv), smul_zero]
  · rintro ⟨w,hw⟩
    obtain ⟨a,ha',hchain⟩ := hjordan v w hv hw
    apply hweak.2.2
    refine ⟨a⁻¹ • V w, ?_⟩
    rw [map_smul, hchain, inv_smul_smul₀ ha', hvp]

#print axioms odd_mode

open Metric JetData

/-- The scalar band estimates and simplicity transfer with both parity components. -/
theorem odd_band (A : StreamPencil E) (a b d : ℝ) (ha : 0.0000167 < ‖directLead‖)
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
    (A.scalar t = 0 → deriv A.scalar t ≠ 0 → ∀ {l : ℝ} {u : Jet ℝ} {mu : ℂ} (V : Jet ℂ → E)
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (Y : Jet ℂ → F) (Q : F →L[ℂ] F),
      (∀ x, Q x = 0 → x = 0) → (∀ v, Shifted l u mu v 0 → Q (Y v) = 0) →
      (∀ x, A.op t x = 0 → ∃ v, Shifted l u mu v 0 ∧ V v = x) →
      (∀ v, Z v → v.u =ᵐ[dx] 0 → V v = 0) →
      (∀ v, Shifted l u mu v 0 → A.op t (V v) = 0) →
      (∀ v w, Z v → Z w → ∀ c : ℂ, V w = c • V v → Y w = c • Y v →
        w.u =ᵐ[dx] c • v.u) →
      (∀ v w, Shifted l u mu v 0 → Shifted l u mu w v.u →
        ∃ a : ℂ, a ≠ 0 ∧ A.op t (V w) = a • A.M (V v)) → Simple l u mu) := by
  obtain ⟨hun,hzn,⟨r,s,v,w,y,z,hU,hv,hZ,hy⟩,h⟩ := h
  obtain ⟨hu,hz,hg,hi,hd,he,hp⟩ := h t ht
  obtain ⟨g,hg⟩ := moment_gap (A.op t) 0.090 (by norm_num) hg
  have ht' : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall] using ht
  obtain ⟨hu',hru⟩ := trial_shape A.U A.u r v w hU hv t ht'
  obtain ⟨hz',hsz⟩ := trial_shape A.Z A.z s y z hZ hy (star t) (by simpa)
  refine ⟨(stream_block A t g r s hun hzn hu hz hg hi hu' hz' hru hsz).1,
    stream_disc A t g hun hzn hu hz hg hi ha a b d hd he hp hnum,
    stream_null A t g r s hun hzn hu hz hg hi hu' hz' hru hsz,
    stream_restrict A t g hun hzn hu hz hg hi,
    ?_⟩
  intro hj hd' l u mu V F _ _ Y Q hQ hY
  exact odd_mode A t g r s hun hzn hu hz hg hi hu' hz' hru hsz hj hd' V Y Q hQ hY

#print axioms odd_band

end Karman.Wake
