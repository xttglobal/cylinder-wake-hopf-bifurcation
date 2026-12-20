import Karman.IncVector
import Mathlib.Analysis.Normed.Operator.Basic

namespace Karman.Wake

/-- Separate the first-order term of the second incident row so the first
row can use the norm of the composition `C.comp F` directly. -/
theorem inc_rows {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y f g : E) (B C F G : E →L[ℝ] E) (r s t u h j k : ℝ)
    (hx : x = f + B x + C y) (hy : y = g + F x + G y)
    (hf : ‖f‖ ≤ r) (hg : ‖g‖ ≤ s)
    (hb : ‖B‖ ≤ h) (hc : ‖C‖ ≤ u) (he : ‖C.comp F‖ ≤ j)
    (hF : ‖F‖ ≤ t) (hG : ‖G‖ ≤ t)
    (ht : t < 1) (hk : k = (h+j) + u*t^2/(1-t)) (hk' : k < 1) :
    let A := (r+u*s/(1-t))/(1-k)
    ‖x‖ ≤ A ∧ ‖y‖ ≤ (s+t*A)/(1-t) := by
  let z := g + G y
  have hy' : y = F x + z := by
    unfold z
    rw [← add_assoc, add_comm (F x) g]
    exact hy
  have hyb : ‖y‖ ≤ ‖z‖ + t * ‖x‖ := by
    calc
      ‖y‖ = ‖z + F x‖ := congrArg norm (hy'.trans (add_comm _ _))
      _ ≤ ‖z‖ + t * ‖x‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (F.le_of_opNorm_le hF x))
  have hxb : ‖x‖ ≤ r + (h+j)*‖x‖ + u*‖z‖ := by
    have hCF : ‖C (F x)‖ ≤ j * ‖x‖ :=
      ((C.comp F).le_opNorm x).trans (mul_le_mul_of_nonneg_right he (norm_nonneg x))
    calc
      ‖x‖ = ‖f + B x + C (F x) + C z‖ :=
        congrArg norm (hx.trans (by rw [hy', map_add, ← add_assoc]))
      _ ≤ r + h*‖x‖ + j*‖x‖ + u*‖z‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (C.le_of_opNorm_le hc z))
        refine (norm_add_le _ _).trans (add_le_add ?_ hCF)
        exact (norm_add_le _ _).trans (add_le_add hf (B.le_of_opNorm_le hb x))
      _ = r + (h+j)*‖x‖ + u*‖z‖ := by rw [add_mul, add_assoc r]
  have hzb : ‖z‖ ≤ s + t^2*‖x‖ + t*‖z‖ := by
    calc
      ‖z‖ ≤ s + t * (‖z‖ + t * ‖x‖) :=
        (norm_add_le g (G y)).trans (add_le_add hg (G.le_of_opNorm_le_of_le hG hyb))
      _ = s + t^2*‖x‖ + t*‖z‖ := by ring
  obtain ⟨h₁, h₂⟩ := inc_vector ‖x‖ ‖z‖ r s t u (h+j) k (norm_nonneg x)
    ((norm_nonneg F).trans hF) ht ((norm_nonneg C).trans hc) hk hk' hxb hzb
  exact ⟨h₁, hyb.trans h₂⟩

#print axioms inc_rows

end Karman.Wake
