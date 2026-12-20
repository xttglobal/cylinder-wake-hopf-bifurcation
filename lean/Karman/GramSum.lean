import Karman.GramRule

namespace Karman.Wake

open MeasureTheory

/-- Summing the squared norms over a finite family preserves the relative
error bound for the quadrature on the unit square. -/
theorem gram_sum (z w : Fin 18 → ℝ) {N : ℕ} (P : Fin N → ℝ → ℝ → ℂ) (A : Fin 18 → Fin 18 → ℝ)
    (e m M q : ℝ) (hz : Function.Injective z)
    (ha : ∀ i j, A i j = (∫ t in Set.Icc (0 : ℝ) 1, (Lagrange.basis Finset.univ z i).eval t *
      (Lagrange.basis Finset.univ z j).eval t) - if i = j then w i else 0)
    (he : 0 ≤ e) (hm : 0 < m) (hM : m ≤ M) (hw : ∀ i, m ≤ w i)
    (hA : (∑ i, ∑ j, A i j ^ 2) ≤ e ^ 2) (hq : e * (2 * M + e) / m ^ 2 ≤ q)
    (hp : ∀ k, Continuous (Function.uncurry (P k)))
    (hx : ∀ k y, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
      ∀ t, P k t y = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I)
    (hy : ∀ k i, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
      ∀ t, P k (z i) t = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) :
    let t := ∑ k, ∑ i, w i * ∑ j, w j * ‖P k (z i) (z j)‖ ^ 2
    |(∑ k, ∫ y in Set.Icc (0 : ℝ) 1, ∫ x in Set.Icc (0 : ℝ) 1, ‖P k x y‖ ^ 2) - t| ≤ q * t := by
  dsimp only
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  exact gram_rule z w (P k) A e m M q hz ha he hm hM hw hA hq (hp k) (hx k) (hy k)

#print axioms gram_sum

end Karman.Wake
