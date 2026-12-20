import Karman.IncRows
import Karman.IncBlocks
import Karman.IncEnergy
import Karman.IncRoot

namespace Karman.Wake

namespace Incident

/- Scalar bounds in `incscalar.py`, lines 67–94.  The two terms in parentheses
in `incK` bound the diagonal block and the composition of off-diagonal blocks. -/
noncomputable def incT : ℝ := 0.052 + 0.00016

noncomputable def incU : ℝ := 2*0.00016 + 23.49*1.01

noncomputable def incK : ℝ :=
  (2*0.052 + 23.49*0.26*0.040 +
    (2*0.00016*incT + 23.49*(0.052*0.255 + 0.00016*1.01))) + incU*incT^2/(1-incT)

noncomputable def incA1 (R₁ R₂ : ℝ) : ℝ :=
  (0.26*R₁ + incU*(R₂/23.44)/(1-incT))/(1-incK)

noncomputable def incA2 (R₁ R₂ : ℝ) : ℝ :=
  (R₂/23.44 + incT*incA1 R₁ R₂)/(1-incT)

end Incident

open Incident

/-- The incident block and source bounds, together with the three scalar
tests, imply the simultaneous velocity and gradient estimates. -/
theorem inc_row_join {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B C F G : E →L[ℝ] E) (l D H J : ℝ)
    (hl : 0 ≤ l) (hl' : l ≤ 23.49) (hd : D < 0.08)
    (hh : H + 0.08 < 1.01) (hj : J + 0.08 < 0.255)
    (hb : ‖B‖ ≤ 2*0.052 + 0.26*l*0.040)
    (hc : ‖C‖ ≤ 2*0.00016 + l*(H+D))
    (he : ‖C.comp F‖ ≤ 2*0.00016*(0.052+0.00016) + l*(0.052*(J+D)+0.00016*(H+D)))
    (hf : ‖F‖ ≤ 0.052+0.00016) (hg : ‖G‖ ≤ 0.052+0.00016)
    (x y f g : E) (S₁ S₂ R₁ R₂ U V : ℝ)
    (hx : x = f + B x + C y) (hy : y = g + F x + G y)
    (h1 : S₁ ≤ R₁) (h2 : S₂ ≤ R₂) (hS : 0 ≤ S₂) (hl0 : 23.44 ≤ l)
    (hf1 : ‖f‖ ≤ 0.26*S₁) (hg1 : ‖g‖ ≤ S₂/l) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hvel : U^2 ≤ ‖x‖^2+‖y‖^2)
    (hgrad : V ≤ S₂/Real.sqrt 2 + l*Real.sqrt (0.052^2+0.00016^2)*U)
    (hk : incK < 0.732)
    (ha : incRoot ((incA1 R₁ R₂)^2+(incA2 R₁ R₂)^2) < 2.5e-7)
    (hc' : R₂*incRoot 2/2 + 23.49*incRoot (0.052^2+0.00016^2)*2.5e-7 < 3.2e-7) :
    U < 2.5e-7 ∧ V < 3.2e-7 := by
  obtain ⟨hB, hC, hCF, hF, hG⟩ :=
    inc_blocks B C F G l D H J hl hl' hd hh hj hb hc he hf hg
  have hr : ‖f‖ ≤ 0.26*R₁ :=
    hf1.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have hs : ‖g‖ ≤ R₂/23.44 :=
    hg1.trans (div_le_div₀ (hS.trans h2) h2 (by norm_num) hl0)
  have rows : ‖x‖ ≤ incA1 R₁ R₂ ∧ ‖y‖ ≤ incA2 R₁ R₂ :=
    inc_rows x y f g B C F G _ _ incT incU _ _ incK hx hy hr hs hB hC hCF hF hG
      (by norm_num [incT]) rfl (hk.trans (by norm_num))
  exact inc_energy ‖x‖ ‖y‖ (incA1 R₁ R₂) (incA2 R₁ R₂) U V S₂ R₂ l 0.052 0.00016
    (incRoot 2) (incRoot (0.052^2+0.00016^2)) (incRoot ((incA1 R₁ R₂)^2+(incA2 R₁ R₂)^2))
    (norm_nonneg _) (norm_nonneg _) rows.1 rows.2 hu hv hvel hgrad hS hl hl' h2
    (sqrt_incRoot _) (sqrt_incRoot _) (sqrt_incRoot _) ha hc'

#print axioms inc_row_join

end Karman.Wake
