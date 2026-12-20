import Karman.CompactStep
import Karman.CompactIter
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- The initial termwise error and up to a million pairwise additions
together satisfy the weighted sum bound in `compact_float`. -/
theorem compact_acc {ι : Type} [Fintype ι] (t : ι → ℝ) (a : ℕ → ι → ℝ) (n : ℕ) (b : ℝ)
    (hn : n ≤ 1000000) (ha : ∀ l i, 0 ≤ a l i) (hb : ∑ i, a n i = b)
    (ht : ∀ i, t i ≤ 1.000000000001 * a 0 i)
    (h : ∀ l < n, ∃ i j, i ≠ j ∧
      0.999999999999999 * (a l i + a l j) ≤ a (l+1) i + a (l+1) j ∧
      ∀ k, k ≠ i → k ≠ j → a l k = a (l+1) k) :
    (∑ i, t i) ≤ 1.00000001 * b := by
  have hsum : (∑ i, t i) ≤ 1.000000000001 * (∑ i, a 0 i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ht i
  have hzero : 0 ≤ ∑ i, a 0 i := Finset.sum_nonneg fun i _ => ha 0 i
  have hfinal : 0.999999999 * (∑ i, a 0 i) ≤ b := by
    rw [← hb]
    refine compact_iter (fun l => ∑ i, a l i) n hn hzero ?_
    intro l hl
    obtain ⟨i, j, hij, hpair, hrest⟩ := h l hl
    exact compact_step (a l) (a (l+1)) i j hij (ha l) hpair hrest
  linarith only [hsum, hzero, hfinal]

#print axioms compact_acc

end Karman.Wake
