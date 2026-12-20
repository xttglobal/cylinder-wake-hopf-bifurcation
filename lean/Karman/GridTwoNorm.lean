import Karman.GramSum
import Karman.GridScalarNorm
import Mathlib.Analysis.InnerProductSpace.Defs

namespace Karman.Wake

open MeasureTheory

/-- Testing the two coordinate vectors in the quadrature estimate bounds
both continuous norms and the corresponding sampled norms. -/
theorem grid_two_norm {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x y : E) (a b : F) (r v : ℝ) (z w : Fin 18 → ℝ) (A : Fin 18 → Fin 18 → ℝ)
    (e m M q : ℝ) (hz : Function.Injective z)
    (ha : ∀ i j, A i j = (∫ t in Set.Icc (0 : ℝ) 1, (Lagrange.basis Finset.univ z i).eval t *
      (Lagrange.basis Finset.univ z j).eval t) - if i = j then w i else 0)
    (he : 0 ≤ e) (hm : 0 < m) (hM : m ≤ M) (hw : ∀ i, m ≤ w i)
    (hA : (∑ i, ∑ j, A i j ^ 2) ≤ e ^ 2) (hq : e * (2 * M + e) / m ^ 2 ≤ q)
    (he' : 0 ≤ q) (hq' : q ≤ 2e-12)
    (h : ∀ α β : ℂ, ∃ (N : ℕ) (P : Fin N → ℝ → ℝ → ℂ),
      (∀ k, Continuous (Function.uncurry (P k))) ∧
      (∀ k y, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
        ∀ t, P k t y = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) ∧
      (∀ k i, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
        ∀ t, P k (z i) t = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) ∧
      ‖α • x + β • y‖ ^ 2 = (∑ k, ∫ t in Set.Icc (0:ℝ) 1, ∫ s in Set.Icc (0:ℝ) 1, ‖P k s t‖ ^ 2) ∧
      ‖α • a + β • b‖ ^ 2 = ∑ k, ∑ i, w i * ∑ j, w j * ‖P k (z i) (z j)‖ ^ 2)
    (hu : ‖a‖ ≤ 1.000000001 * r) (hv : ‖b‖ ≤ 1.000000001 * v) :
    (‖x‖ ≤ 1.00000001 * r ∧ ‖a‖ ≤ 1.00000000001 * ‖x‖) ∧
    (‖y‖ ≤ 1.00000001 * v ∧ ‖b‖ ≤ 1.00000000001 * ‖y‖) := by
  have hnorm (α β : ℂ) :
      |‖α • x + β • y‖ ^ 2 - ‖α • a + β • b‖ ^ 2| ≤ q * ‖α • a + β • b‖ ^ 2 := by
    obtain ⟨N, P, hp, hx, hy, hcont, hgrid⟩ := h α β
    rw [hcont, hgrid]
    exact gram_sum z w P A e m M q hz ha he hm hM hw hA hq hp hx hy
  constructor
  · refine grid_scalar_norm (norm_nonneg x) (norm_nonneg a) hq' ?_ hu
    simpa only [one_smul, zero_smul, add_zero] using hnorm 1 0
  · refine grid_scalar_norm (norm_nonneg y) (norm_nonneg b) hq' ?_ hv
    simpa only [zero_smul, zero_add, one_smul] using hnorm 0 1

#print axioms grid_two_norm

end Karman.Wake
