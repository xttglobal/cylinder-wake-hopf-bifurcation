import Karman.CorrectedAt
import Karman.SchurDisc
import Karman.ResidualPair

namespace Karman.Wake
open ContinuousLinearMap (adjoint)
open JetData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The two residual tests and the trial pairing control the actual scalar on
the complex and real sets. The comparison uses the direct linear entry. -/
theorem stream_disc
    (A : StreamPencil E) (t : ℂ) (g : E →L[ℂ] ℂ)
    (hun : ‖A.u‖ = 1) (hzn : ‖A.z‖ = 1)
    (hu : ‖A.op t A.u‖ ≤ 0.0128) (hz : ‖ContinuousLinearMap.adjoint (A.op t) A.z‖ ≤ 0.0054)
    (hg : ∀ x, g x = 0 → 0.090 * ‖x‖ ≤ ‖A.op t x‖)
    (hi : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (A.op t + K) → Function.Surjective (A.op t + K))
    (ha : 0.0000167 < ‖directLead‖) (a b d : ℝ)
    (hd : ‖A.op t (A.U t)‖ ≤ a)
    (he : ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ b)
    (hp : ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - directLead*t‖ ≤ 0.00000037 + d)
    (h : (a = 0.000149 ∧ b = 0.000270 ∧ d = 0.00000079 ∨
          a = 0.000121 ∧ b = 0.000189 ∧ d = 0.00000037)) :
    ‖A.scalar t - directLead*t‖ <
      (if d = 0.00000079 then 0.110 else 0.068) * ‖directLead‖ := by
  obtain ⟨hx,hc,hy,_⟩ := corrected_pair_at A t g hun hzn hu hz hg hi
  have h := schur_disc (A.op t) A.u A.z (A.U t) (A.Z (star t)) _ _ directLead t
    ha hzn hu hz (fun v huv hv => plane_vector _ g _ hg A.u v hun hv huv)
    hx hy (by rwa [sub_sub_cancel]) a b d hd he hp h
  simpa only [sub_sub_cancel, StreamPencil.scalar] using h

/-- The same correction with restricted trial sums may use either
linear entry. This also applies on the frozen circle. -/
theorem stream_restrict
    (A : StreamPencil E) (t : ℂ) (g : E →L[ℂ] ℂ)
    (hun : ‖A.u‖ = 1) (hzn : ‖A.z‖ = 1)
    (hu : ‖A.op t A.u‖ ≤ 0.0128) (hz : ‖ContinuousLinearMap.adjoint (A.op t) A.z‖ ≤ 0.0054)
    (hg : ∀ x, g x = 0 → 0.090 * ‖x‖ ≤ ‖A.op t x‖)
    (hi : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (A.op t + K) → Function.Surjective (A.op t + K))
    (B : ℂ) (k : ℕ) (S D G : ℝ) (ha : 0.0000167 < ‖B‖)
    (hd : ‖A.op t (A.U t)‖ ≤ direct S D G)
    (he : ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ JetData.adjoint S D G)
    (hp : ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - B*t‖ ≤ poly S D k + flow S D G) :
    ‖A.scalar t - B*t‖ ≤
      ((poly S D k + flow S D G + direct S D G * JetData.adjoint S D G / 0.088) / 0.0000167) *
        ‖B‖ := by
  obtain ⟨hx,hc,hy,_⟩ := corrected_pair_at A t g hun hzn hu hz hg hi
  have h := residual_pair (A.op t) A.u A.z (A.U t) (A.Z (star t)) _ _ B t k S D G
    ha hzn hu hz (fun v huv hv => plane_vector _ g _ hg A.u v hun hv huv)
    hx hy (by rwa [sub_sub_cancel]) hd he hp
  simpa only [sub_sub_cancel, StreamPencil.scalar] using h

#print axioms stream_disc
#print axioms stream_restrict
end Karman.Wake
