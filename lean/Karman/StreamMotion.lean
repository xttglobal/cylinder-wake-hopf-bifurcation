import Karman.MovingPair
import Karman.StreamPencil
import Karman.JetData

/-! Motion of the stream pencil paired against the corrected trials. -/

namespace Karman.Wake

/-- Separate the trial pairing, the two first corrections and the mixed correction
before collecting the inside and outside estimates. -/
theorem stream_motion {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : StreamPencil E) (t : ℂ) (D : E →L[ℂ] E) (a b C N : ℝ)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (ha : ‖A.U t - A.primal t‖ ≤ a)
    (hb : ‖A.Z (star t) - A.dual (star t)‖ ≤ b)
    (h0 : ‖inner ℂ (A.Z (star t)) (D (A.U t))‖ ≤ LC * (0.034*C + 1.1e-12*N))
    (h1 : ∀ x, ‖inner ℂ (A.Z (star t)) (D x)‖ ≤
      LC * (1.27 * ‖x‖ / 0.186 * C + 9e-6 * ‖x‖ / 0.186 * N))
    (h2 : ∀ y, ‖inner ℂ y (D (A.U t))‖ ≤ LC * (12.7 * ‖y‖ * C + 3.2e-6 * ‖y‖ * N))
    (h3 : ∀ x y, ‖inner ℂ y (D x)‖ ≤
      LC * (92 * ‖x‖ * ‖y‖ * C + ‖x‖ * ‖y‖ / 0.186 * N)) :
    ‖inner ℂ (A.dual (star t)) (D (A.primal t))‖ ≤
      LC * (insidePrice a b * C + outsidePrice a b * N) := by
  have hc : 0 < LC := by
    rw [LC, Rat.cast_pos]
    decide +kernel
  have ha₀ := (norm_nonneg _).trans ha
  have hb₀ := (norm_nonneg _).trans hb
  let X := A.U t - A.primal t
  let Y := A.Z (star t) - A.dual (star t)
  have hp : A.primal t = A.U t - X := (sub_sub_cancel _ _).symm
  have hd : A.dual (star t) = A.Z (star t) - Y := (sub_sub_cancel _ _).symm
  rw [hp, hd, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add h0 (h1 X)))
    ((norm_sub_le _ _).trans (add_le_add (h2 Y) (h3 X Y)))).trans ?_
  calc
    _ = LC * (insidePrice ‖X‖ ‖Y‖ * C + outsidePrice ‖X‖ ‖Y‖ * N) := by
      simp only [insidePrice, outsidePrice, add_mul, mul_add]
      ac_rfl
    _ ≤ _ := by
      unfold insidePrice outsidePrice
      gcongr <;> assumption

#print axioms stream_motion

end Karman.Wake
