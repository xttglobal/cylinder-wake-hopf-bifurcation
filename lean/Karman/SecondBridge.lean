import Karman.OverlapForce
import Karman.ResponseCenter
import Karman.DoubleBudget
import Karman.PairNorm

namespace Karman.Wake
namespace Products
noncomputable def center : ℂ := ⟨-0.00000005024,-0.000000167052⟩

/-- The error in the fixed-field pencil and the four mixed product estimates
are kept separate from the two rational tests in doublecheck and tight. -/
theorem bridge {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (m : Products) (c : ℂ) (rad rh rd dd : ℝ)
    (budget : pairNorm (c - center) + rad + 1.0011/0.0733*rh*rd < 3.922/10^9)
    (r₁ : rh < 0.00003613) (r₂ : rd < 0.000006472) (d₂ : dd < 0.001249)
    (price : m.radius < 0.1161 / 1000000)
    (T : F →L[ℂ] F) (h h₀ d₀ q : F) (B L : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (P Z x y : E) (n : E → ℝ) (u v r s f : ℝ)
    (inv : ∀ v, ‖v‖ ≤ 1.0011 / 0.0733 * ‖T v‖)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (sol : T h = B (P+x) (P+x))
    (adj : ∀ w, inner ℂ q w = inner ℂ (L P Z) w - inner ℂ d₀ (T w))
    (hc : ‖inner ℂ (L P Z) h₀ + inner ℂ d₀ (B P P - T h₀) - c‖ ≤ rad)
    (pr : ‖B P P - T h₀‖ ≤ rh) (du : ‖q‖ ≤ rd) (hd : ‖d₀‖ ≤ dd)
    (hn : ∀ v, 0 ≤ n v) (hp : n P ≤ roundRoot m.pp) (hz : n Z ≤ roundRoot m.zz)
    (hf : 0 ≤ f) (hY : n x ^ 2 ≤ 1 / (2*Real.pi) * f^2)
    (hF : f^4 ≤ ‖x‖^4 * (Real.pi / 0.186^2))
    (hB : ∀ v w, ‖B v w‖ ≤ W/Real.sqrt 2 * n v * n w)
    (h₁ : ∀ v w, ‖L v w‖ ≤ (c₄ 0.186+c₄ 0.373)*n w*‖v‖)
    (h₂ : ∀ v w, ‖L v w‖ ≤ Real.sqrt 2*n v*(c₄ 0.373*‖w‖))
    (hm : 0 ≤ m.hp)
    (hu : u^2 + (0.186*v)^2 ≤ a^2) (hr : r^2 + (0.186*s)^2 ≤ a^2)
    (h₃ : ‖inner ℂ d₀ (B P x + B x P)‖ ≤ W * (m.pd*u + m.ld*v))
    (h₄ : ‖inner ℂ (L x Z + L P y) h₀‖ ≤ m.hz*r + m.kz*s + Real.sqrt 2*m.hp*b)
    (h₅ : ‖inner ℂ (L x y) h₀‖ ≤ Real.sqrt 2 * roundRoot m.hh * c₄ 0.186 * a * b) :
    ‖1000000 * inner ℂ (L (P+x) (Z+y)) h - ⟨-0.05024,-0.167052⟩‖ ≤ 0.1161 := by
  have hcc := double_budget hc (pair_norm _) (norm_nonneg _) (norm_nonneg _) pr du budget
  have hx' := (fourth (by norm_num : (0:ℝ) < 0.186) (norm_nonneg x) hf hY hF).trans
    (mul_le_mul_of_nonneg_left hx (c₄_nn _))
  obtain ⟨hR,hS⟩ := m.changes B L P Z x y n hn hp hz hx hy hx' hB h₁ h₂
  have hp' := m.paired B L P Z x y d₀ h₀ n hn hx' hB (hd.trans d₂.le) hm hu hr h₃ h₄ h₅
  have bound := response_center T (B P P) (L P Z) h h₀ d₀ q _ _ m.R m.S adj
    (sol.trans (add_sub_cancel _ _).symm) inv hR hS center hcc (pr.trans r₁.le)
    (du.trans r₂.le) (by apply Complex.ext <;> norm_num [center,Complex.mul_re,Complex.mul_im])
    (m.first + m.second) hp' (by rw [← add_assoc]; exact price.le)
  rw [add_sub_cancel] at bound
  exact bound

#print axioms bridge
end Products
end Karman.Wake

