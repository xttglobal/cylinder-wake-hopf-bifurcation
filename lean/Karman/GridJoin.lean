import Karman.GramSum
import Karman.GridDot
import Karman.GridFee

namespace Karman.Wake

open MeasureTheory

/-- Combine the polynomial quadrature estimate for linear combinations with
the entrywise rounding bounds for the sampled inner product. -/
theorem grid_join {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x y : E) (a b : F) (r v : ℝ) (d : ℂ) (z w : Fin 18 → ℝ) (A : Fin 18 → Fin 18 → ℝ)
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
    (hu : ‖a‖ ≤ 1.000000001*r) (hv : ‖b‖ ≤ 1.000000001*v)
    (hd : ∃ (n : ℕ) (u v t : Fin n → ℂ), (∑ i, ‖u i‖^2) = ‖a‖^2 ∧ (∑ i, ‖v i‖^2) = ‖b‖^2 ∧
      inner ℂ a b = ∑ i, star (u i) * v i ∧ d = ∑ i, t i ∧
      (∀ i, ‖star (u i) * v i - t i‖ ≤ 9.99e-9*‖u i‖*‖v i‖ + 1/10^160) ∧ n ≤ 10^20) :
    ‖inner ℂ x y - d‖ ≤ 1e-8*r*v + 1/10^140 := by
  have hnorm (α β : ℂ) :
      |‖α • x + β • y‖ ^ 2 - ‖α • a + β • b‖ ^ 2| ≤ q * ‖α • a + β • b‖ ^ 2 := by
    obtain ⟨N, P, hp, hx, hy, hcont, hgrid⟩ := h α β
    rw [hcont, hgrid]
    exact gram_sum z w P A e m M q hz ha he hm hM hw hA hq hp hx hy
  refine grid_fee x y a b r v d q ?_ ?_ he' hq' hu hv ?_
  · intro c
    simpa only [one_smul] using hnorm 1 c
  · simpa only [zero_smul, zero_add, one_smul] using hnorm 0 1
  · obtain ⟨n, u, u', t, ha', hb', hs, hd', herr, hn⟩ := hd
    exact grid_dot u u' t ‖a‖ ‖b‖ (inner ℂ a b) d (norm_nonneg _) (norm_nonneg _)
      ha' hb' hs hd' herr (by simpa only [Fintype.card_fin] using hn)

#print axioms grid_join

end Karman.Wake
