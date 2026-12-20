import Karman.OverlapTensor
import Karman.OverlapMix
import Karman.OverlapFourth
import Karman.OverlapCurl
import Karman.OverlapLinear

namespace Karman.Wake
open MeasureTheory

/-- The four measured mixed products price the two curl contributions.
The fifth prices the undifferentiated tensor. The last estimate only needs
the fourth moment of the trial. Here p,r represent the curl and velocity of x. -/
theorem overlap_fixed {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (l : ℝ) (P Z x y : E) (h₀ d₀ : F) (B L : E →ₗ[ℝ] E →ₗ[ℝ] F) (m : Products)
    (a b : E → Point → ℂ) (c d : F → Point → ℂ)
    (data :
      let X := fun v => density (a v) (b v)
      let Y := fun w => density (c w) (d w)
      ∃ (p q r s p' q' r' s' : G) (g k : Point → ℂ),
        ‖p‖^2 + (0.186*‖r‖)^2 ≤ ‖x‖^2 ∧ ‖p'‖^2 + (0.186*‖r'‖)^2 ≤ ‖x‖^2 ∧
        ‖inner ℂ d₀ (B P x + B x P)‖ = (l/4)*‖inner ℂ p q + inner ℂ r s‖ ∧
        ‖inner ℂ (L x Z) h₀‖ = ‖inner ℂ p' q' + inner ℂ r' s'‖ ∧
        ‖q‖^2 = (∫ t, ‖a P t * star (d d₀ t) - b P t * star (c d₀ t)‖^2 ∂dx) ∧
        ‖s‖^2 = (∫ t, ‖g t‖^2 * Y d₀ t ∂dx) ∧
        ‖q'‖^2 = (∫ t, ‖c h₀ t * star (b Z t) - d h₀ t * star (a Z t)‖^2 ∂dx) ∧
        ‖s'‖^2 = (∫ t, ‖k t‖^2 * X Z t ∂dx) ∧
        Real.sqrt (∫ t, X P t * Y d₀ t ∂dx) ≤ m.pd ∧
        Real.sqrt (∫ t, ‖g t‖^2 * Y d₀ t ∂dx) ≤ m.ld ∧
        Real.sqrt (∫ t, Y h₀ t * X Z t ∂dx) ≤ m.hz ∧
        Real.sqrt (∫ t, ‖k t‖^2 * X Z t ∂dx) ≤ m.kz ∧
        Real.sqrt (∫ t, X P t * Y h₀ t ∂dx) ≤ m.hp ∧
        Real.sqrt (∫ t, Y h₀ t ^ 2 ∂dx) ≤ m.hh)
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762)
    (ha : ‖x‖ ≤ Products.a) (hb : ‖y‖ ≤ Products.b)
    (hx : ∀ v, MemLp (density (a v) (b v)) 2 dx)
    (hy : ∀ w, MemLp (density (c w) (d w)) 2 dx)
    (hx₄ : fourthNorm (a x) (b x) ≤ Products.c₄ 0.186 * ‖x‖)
    (hT : ∀ v w, ∃ (T : F → G) (S : G),
      (∀ z, ‖T z‖ ^ 2 = ∫ t, 2 * (‖star (a v t)*c z t-star (b v t)*d z t‖^2 +
        ‖star (a v t)*d z t+star (b v t)*c z t‖^2) ∂dx) ∧
      2 * ‖S‖ ^ 2 ≤ ‖w‖ ^ 2 ∧ ∀ z, ‖inner ℂ (L v w) z‖ = ‖inner ℂ (T z) S‖) :
    ∃ u v r s : ℝ, 0 ≤ m.hp ∧ u^2+(0.186*v)^2 ≤ Products.a^2 ∧
      r^2+(0.186*s)^2 ≤ Products.a^2 ∧
      ‖inner ℂ d₀ (B P x + B x P)‖ ≤ Products.W * (m.pd*u + m.ld*v) ∧
      ‖inner ℂ (L x Z + L P y) h₀‖ ≤ m.hz*r + m.kz*s + Real.sqrt 2*m.hp*Products.b ∧
      ‖inner ℂ (L x y) h₀‖ ≤ Real.sqrt 2 * roundRoot m.hh * Products.c₄ 0.186 * Products.a * Products.b := by
  obtain ⟨p,q,r,s,p',q',r',s',g,k,hp,hp',he,he',hq,hs,hq',hs',hpd,hld,hhz,hkz,hhp,hhh⟩ := data
  have starX (v : E) : ∀ᵐ t ∂dx, density (a v) (b v) t = ‖star (a v t)‖^2 + ‖star (b v t)‖^2 :=
    ae_of_all _ fun t => by simp only [norm_star, density]
  have starY (w : F) : ∀ᵐ t ∂dx, density (c w) (d w) t = ‖star (c w t)‖^2 + ‖star (d w t)‖^2 :=
    ae_of_all _ fun t => by simp only [norm_star, density]
  have hxx := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hyy := pow_le_pow_left₀ (norm_nonneg _) hb 2
  refine ⟨‖p‖,‖r‖,‖p'‖,‖r'‖,(Real.sqrt_nonneg _).trans hhp,hp.trans hxx,hp'.trans hxx,?_,?_,?_⟩
  · apply overlap_force _ p q r s _ _ l hl he
    · exact overlap_curl dx (a P) (b P) _ _ _ _ _ _ (ae_of_all _ fun _ => rfl) (starY d₀)
        (hx P) (hy d₀) hpd hq
    · rwa [← hs, Real.sqrt_sq (norm_nonneg _)] at hld
  · rw [inner_add_left]
    refine (norm_add_le _ _).trans (add_le_add (overlap_linear _ p' q' r' s' _ _ he' ?_ ?_) ?_)
    · exact overlap_curl dx (c h₀) (d h₀) _ _ _ _ _ _ (ae_of_all _ fun _ => rfl) (starX Z)
        (hy h₀) (hx Z) hhz hq'
    · rwa [← hs', Real.sqrt_sq (norm_nonneg _)] at hkz
    · obtain ⟨T,S,ht,hS,h⟩ := hT P y
      rw [h h₀]
      exact overlap_mix dx _ _ _ _ (c h₀) (d h₀) _ _ _ _ ((norm_nonneg _).trans hb)
        (starX P) (ae_of_all _ fun _ => rfl) (hx P) (hy h₀) hhp (ht h₀) (hS.trans hyy)
  · obtain ⟨T,S,ht,hS,h⟩ := hT x y
    have h₁ := hx₄.trans (mul_le_mul_of_nonneg_left ha (Products.c₄_nn _))
    have h₂ := overlap_root (c h₀) (d h₀) _ hhh
    rw [h h₀, mul_assoc (Real.sqrt 2 * roundRoot m.hh)]
    apply overlap_tensor dx _ _ _ _ (c h₀) (d h₀) _ _ _ _ _ ((Real.sqrt_nonneg _).trans h₁)
      ((Real.sqrt_nonneg _).trans h₂) ((norm_nonneg _).trans hb)
      (starX x) (ae_of_all _ fun _ => rfl) (hx x) (hy h₀) _ _ (ht h₀) (hS.trans hyy)
    · exact (Real.sqrt_le_iff.mp (Real.sqrt_le_iff.mp h₁).2).2.trans_eq (by ring)
    · exact (Real.sqrt_le_iff.mp (Real.sqrt_le_iff.mp h₂).2).2.trans_eq (by ring)

#print axioms overlap_fixed
end Karman.Wake
