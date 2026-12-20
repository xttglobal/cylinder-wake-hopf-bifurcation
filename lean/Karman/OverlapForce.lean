import Karman.OverlapPrice
import Karman.SecondForce
import Karman.SecondOutput
import Karman.SecondQuad

namespace Karman.Wake.Products
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The first two radii use the same upward rounding as the overlap check.
In the output estimate the mass weight .373 applies to the second-harmonic test. -/
theorem changes (m : Products) (B L : E →ₗ[ℝ] E →ₗ[ℝ] F) (P Z x y : E)
    (n : E → ℝ) (hn : ∀ v, 0 ≤ n v)
    (hp : n P ≤ roundRoot m.pp) (hz : n Z ≤ roundRoot m.zz)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hx' : n x ≤ c₄ 0.186*a)
    (hB : ∀ v w, ‖B v w‖ ≤ W/Real.sqrt 2 * n v * n w)
    (h₁ : ∀ v w, ‖L v w‖ ≤ (c₄ 0.186+c₄ 0.373)*n w*‖v‖)
    (h₂ : ∀ v w, ‖L v w‖ ≤ Real.sqrt 2*n v*(c₄ 0.373*‖w‖)) :
    ‖B (P+x) (P+x) - B P P‖ ≤ m.R ∧ ‖L (P+x) (Z+y) - L P Z‖ ≤ m.S := by
  have hw : 0 ≤ W := by norm_num [W]
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hc := c₄_nn 0.186
  have hd := c₄_nn 0.373
  have hpp := root_nn m.pp
  have hr := sqrt_roundRoot 2
  constructor
  · refine (second_force B P x n _ _ _ _ hw hn hp hx' hB).trans ?_
    unfold R
    gcongr
  · refine (second_output L P Z x y n _ _ _ _ _ _ hc hd hn hp hz hx hx' hy h₁ h₂).trans ?_
    unfold S
    gcongr

/-- Separate the two trial pairings into their linear and quadratic parts.
Only the linear terms require product moments of fixed fields. -/
theorem paired (m : Products) (B L : E →ₗ[ℝ] E →ₗ[ℝ] F) (P Z x y : E)
    (d h : F) (n : E → ℝ) (hn : ∀ v, 0 ≤ n v) (hx' : n x ≤ c₄ 0.186*a)
    (hB : ∀ v w, ‖B v w‖ ≤ W/Real.sqrt 2 * n v * n w)
    (hd : ‖d‖ ≤ 0.001249) (hm : 0 ≤ m.hp)
    {u v r s : ℝ} (hu : u^2 + (0.186*v)^2 ≤ a^2) (hr : r^2 + (0.186*s)^2 ≤ a^2)
    (h₁ : ‖inner ℂ d (B P x + B x P)‖ ≤ W * (m.pd*u + m.ld*v))
    (h₂ : ‖inner ℂ (L x Z + L P y) h‖ ≤ m.hz*r + m.kz*s + Real.sqrt 2*m.hp*b)
    (h₄ : ‖inner ℂ (L x y) h‖ ≤ Real.sqrt 2 * roundRoot m.hh * c₄ 0.186 * a * b) :
    ‖inner ℂ d (B (P+x) (P+x) - B P P)‖ +
      ‖inner ℂ (L (P+x) (Z+y) - L P Z) h‖ ≤ m.first + m.second := by
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hw : 0 ≤ W := by norm_num [W]
  have h₃ : ‖B x x‖ ≤ W / Real.sqrt 2 * (c₄ 0.186 * a)^2 := by
    refine (hB x x).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn x) hx' 2)
      (div_nonneg hw (Real.sqrt_nonneg _))
  refine (second_quad B L P Z x y d h ha hb hw (c₄_nn _) hd h₁ h₂ h₃ h₄).trans
    (add_le_add ?_ m.second_le)
  rw [← add_assoc]
  exact m.first_le hm hu hr

#print axioms changes
#print axioms paired
end Karman.Wake.Products
