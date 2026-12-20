import Karman.GramLine
import Karman.GramPlane

namespace Karman.Wake

open MeasureTheory

/-- The one-dimensional Gram discrepancy controls the relative error of the
18-by-18 quadrature for the squared norm of a complex polynomial on the square.
For the second variable the degree bound is needed only at the first nodes. -/
theorem gram_rule (z w : Fin 18 → ℝ) (p : ℝ → ℝ → ℂ) (A : Fin 18 → Fin 18 → ℝ)
    (e m M q : ℝ) (hz : Function.Injective z)
    (ha : ∀ i j, A i j = (∫ t in Set.Icc (0 : ℝ) 1, (Lagrange.basis Finset.univ z i).eval t *
      (Lagrange.basis Finset.univ z j).eval t) - if i = j then w i else 0)
    (he : 0 ≤ e) (hm : 0 < m) (hM : m ≤ M) (hw : ∀ i, m ≤ w i)
    (hA : (∑ i, ∑ j, A i j ^ 2) ≤ e ^ 2) (hq : e * (2 * M + e) / m ^ 2 ≤ q)
    (hp : Continuous (Function.uncurry p))
    (hx : ∀ y, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
      ∀ t, p t y = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I)
    (hy : ∀ i, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
      ∀ t, p (z i) t = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) :
    let t := ∑ i, w i * ∑ j, w j * ‖p (z i) (z j)‖ ^ 2
    |(∫ y in Set.Icc (0 : ℝ) 1, ∫ x in Set.Icc (0 : ℝ) 1, ‖p x y‖ ^ 2) - t| ≤ q * t := by
  have hd {a : Polynomial ℝ} (h : a.degree < 18) : a.degree < Fintype.card (Fin 18) := by
    rw [Fintype.card_fin]
    exact h.trans_le (by decide)
  refine gram_plane w z p e m M q hm hM he (fun i => hm.le.trans (hw i)) hp ?_ ?_ hq
  · intro y
    obtain ⟨a, b, ha', hb', h⟩ := hx y
    exact gram_line z w a b (fun t => p t y) A e m hz (hd ha') (hd hb') h ha he hm hw hA
  · intro i
    obtain ⟨a, b, ha', hb', h⟩ := hy i
    exact gram_line z w a b (p (z i)) A e m hz (hd ha') (hd hb') h ha he hm hw hA

#print axioms gram_rule

end Karman.Wake
