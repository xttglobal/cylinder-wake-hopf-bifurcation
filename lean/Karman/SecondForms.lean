import Karman.SymForce
import Karman.CurlTerms
import Karman.CurlProduct
import Karman.TensorAdj
import Karman.OverlapPrice
import Karman.Statement

namespace Karman.Wake
open MeasureTheory

/-- The symmetric stress controls the second harmonic forcing. The curl and
adjoint tensor representations give separate bounds for the two slots of `L`. -/
theorem second_forms {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (l : ℝ) (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (B L : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (n : E → ℝ) (m : F → ℝ) (hn : ∀ v, 0 ≤ n v) (hm : ∀ w, 0 ≤ m w)
    (hn' : ∀ v, n v ≤ Products.c₄ 0.186 * ‖v‖) (hm' : ∀ w, m w ≤ Products.c₄ 0.373 * ‖w‖)
    (a b : E → Point → ℂ) (c d : F → Point → ℂ) (X : E → Point → ℝ) (Y : F → Point → ℝ)
    (hx : ∀ v, (∀ᵐ t ∂dx, X v t = ‖a v t‖^2 + ‖b v t‖^2) ∧ MemLp (X v) 2 dx ∧
      (∫ t, X v t ^ 2 ∂dx) ≤ n v ^ 4)
    (hy : ∀ w, (∀ᵐ t ∂dx, Y w t = ‖c w t‖^2 + ‖d w t‖^2) ∧ MemLp (Y w) 2 dx ∧
      (∫ t, Y w t ^ 2 ∂dx) ≤ m w ^ 4)
    (hB : ∀ v w, ∃ (T : G) (S : F →ₗ[ℂ] G),
      ‖T‖ ^ 2 = (∫ t, 2 * (‖a v t*a w t-b v t*b w t‖^2 + ‖a v t*b w t+b v t*a w t‖^2) ∂dx) ∧
      (∀ z, 2 * ‖S z‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
      ∀ z, inner ℂ (B v w) z = ((↑(l/4:ℝ):ℂ) / 2) * inner ℂ T (S z))
    (hL : ∀ v w z, ∃ p q r s : G, inner ℂ (L v w) z = inner ℂ p q + inner ℂ r s ∧
      ‖p‖ ≤ ‖v‖ ∧ ‖r‖ ≤ ‖z‖ ∧
      ‖q‖^2 = (∫ t, ‖c z t * star (b w t) - d z t * star (a w t)‖ ^ 2 ∂dx) ∧
      ‖s‖^2 = (∫ t, ‖a v t*b w t-b v t*a w t‖^2 ∂dx))
    (hT : ∀ v w, ∃ (T : F → G) (S : G),
      (∀ z, ‖T z‖ ^ 2 = ∫ t, 2 * (‖star (a v t)*c z t-star (b v t)*d z t‖^2 +
        ‖star (a v t)*d z t+star (b v t)*c z t‖^2) ∂dx) ∧
      2 * ‖S‖ ^ 2 ≤ ‖w‖ ^ 2 ∧ ∀ z, ‖inner ℂ (L v w) z‖ = ‖inner ℂ (T z) S‖) :
    (∀ v w, ‖B v w‖ ≤ Products.W/Real.sqrt 2 * n v * n w) ∧
    (∀ v w, ‖L v w‖ ≤ (Products.c₄ 0.186+Products.c₄ 0.373)*n w*‖v‖) ∧
    (∀ v w, ‖L v w‖ ≤ Real.sqrt 2*n v*(Products.c₄ 0.373*‖w‖)) := by
  have hxstar (v : E) : ∀ᵐ t ∂dx, X v t = ‖star (a v t)‖^2 + ‖star (b v t)‖^2 := by
    simpa only [norm_star] using (hx v).1
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    obtain ⟨T, S, ht, hs, he⟩ := hB v w
    have bounds : (0 : ℝ) ≤ 23.4639607 ∧ (23.4639762 : ℝ) ≤ 23.464021 := by
      simp only [← Rat.cast_ofScientific (K := ℝ), Rat.cast_nonneg, Rat.cast_le]
      decide +kernel
    have h₀ : 0 ≤ l / 4 := div_nonneg (bounds.1.trans hl.1.le) (by norm_num)
    have hw : l / 4 ≤ Products.W :=
      div_le_div_of_nonneg_right (hl.2.le.trans bounds.2) (by norm_num)
    exact sym_force dx (B v w) T S (a v) (b v) (a w) (b w) (X v) (X w)
      (n v) (n w) (l / 4) Products.W (hn v) (hn w) h₀ hw (hx v).1 (hx w).1
      (hx v).2.1 (hx w).2.1 (hx v).2.2 (hx w).2.2 ht hs he
  · intro v w
    refine curl_terms (H := G) v (L v w) (Products.c₄ 0.186) (Products.c₄ 0.373)
      (n w) (Products.c₄_nn _) (Products.c₄_nn _) (hn w) ?_
    intro z
    obtain ⟨p, q, r, s, he, hp, hr, hq, hs⟩ := hL v w z
    refine ⟨p, q, r, s, he, hp, ?_, hr, ?_⟩
    · have h := curl_product dx (c z) (d z) (fun t => star (a w t)) (fun t => star (b w t))
        (fun t => c z t * star (b w t) - d z t * star (a w t)) (Y z) (X w)
        (m z) (n w) ‖q‖ (hm z) (hn w) (hy z).1 (hxstar w) (hy z).2.1 (hx w).2.1
        (hy z).2.2 (hx w).2.2 (Filter.Eventually.of_forall fun _ => rfl) hq
      exact h.trans (mul_le_mul_of_nonneg_right (hm' z) (hn w))
    · have h := curl_product dx (a v) (b v) (a w) (b w)
        (fun t => a v t * b w t - b v t * a w t) (X v) (X w)
        (n v) (n w) ‖s‖ (hn v) (hn w) (hx v).1 (hx w).1 (hx v).2.1 (hx w).2.1
        (hx v).2.2 (hx w).2.2 (Filter.Eventually.of_forall fun _ => rfl) hs
      exact h.trans (mul_le_mul_of_nonneg_right (hn' v) (hn w))
  · intro v w
    obtain ⟨T, S, ht, hs, he⟩ := hT v w
    exact tensor_adj dx (L v w) T S (fun t => star (a v t)) (fun t => star (b v t))
      c d (X v) Y (n v) (Products.c₄ 0.373) ‖w‖ (hn v) (Products.c₄_nn _) (norm_nonneg _)
      (hxstar v) (fun z => (hy z).1) (hx v).2.1 (fun z => (hy z).2.1) (hx v).2.2
      (fun z => (hy z).2.2.trans (pow_le_pow_left₀ (hm z) (hm' z) 4)) ht hs he

#print axioms second_forms

end Karman.Wake
