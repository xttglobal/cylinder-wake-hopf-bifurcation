import Karman.PairData
import Karman.StreamBand
import Karman.SchurPair

namespace Karman.Wake
open JetData

/-- The complementary correction costs the product of the two residuals
divided by the gap. The entries retained in the model stay out of the error. -/
theorem pair_correct {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : StreamPencil E) (s t : ℂ)
    (hu : ‖A.u‖ = 1) (hz : ‖A.z‖ = 1)
    (hb : ‖A.op t A.u‖ ≤ 0.0128) (hc : ‖ContinuousLinearMap.adjoint (A.op t) A.z‖ ≤ 0.0054)
    (hg : ∀ x y : E, (∀ p q : ℂ, ‖A.op t (p • x + q • y)‖ ≤ 0.090 * ‖p • x + q • y‖) →
          ¬ LinearIndependent ℂ ![x, y])
    (hi : ∀ K : E →L[ℂ] E, IsCompactOperator K →
          Function.Injective (A.op t + K) → Function.Surjective (A.op t + K))
    (hr : ‖A.op t (A.U t)‖ ≤ direct 0.028 1 0.00000001437)
    (hd : ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ JetData.adjoint 0.028 1 0.00000001437)
    (hp : ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - pairModel s t‖ ≤
      poly 0.028 1 0 - pairDiscard + flow 0.028 1 0.00000001437) :
    ‖A.scalar t / T0 - pairModel s t / T0‖ ≤ pairError / T0 := by
  obtain ⟨g, hgap⟩ := moment_gap (A.op t) 0.090 (by norm_num) hg
  obtain ⟨_, ⟨c, hpr⟩, hy, _, hx, _⟩ := corrected_pair_at A t g hu hz hb hc hgap hi
  rw [← mul_one (pairModel s t)] at hp
  have h := schur_pair (A.op t) (A.U t) (A.Z (star t)) (A.U t - A.primal t)
    (A.Z (star t) - A.dual (star t)) _ (A.scalar t) (pairModel s t) 1 0.088 _ _ _
    (by norm_num) hx hr hd (fun x => ((A.op t).adjoint_inner_left x _).symm)
    (by rw [sub_sub_cancel, hpr, inner_smul_right, inner_eq_zero_symm.mp hy, mul_zero])
    (by rw [sub_sub_cancel, sub_sub_cancel, StreamPencil.scalar]) hp
  have hT : 0 < T0 := by
    rw [T0, Rat.cast_pos]
    decide +kernel
  rw [← sub_div, Complex.norm_div, Complex.norm_of_nonneg hT.le]
  apply div_le_div_of_nonneg_right _ hT.le
  have he : (0.0000167 : ℝ) ≠ 0 := by norm_num
  simpa only [pairError, jetRatio, div_mul_cancel₀ _ he, sub_add_eq_add_sub, mul_one] using h

#print axioms pair_correct

end Karman.Wake
