import Karman.GramEntry
import Karman.GramSymSum
import Karman.GramInflate
import Karman.GramLast

/-! # Transfer of the one-dimensional exact Gram computation to quadrature -/

namespace Karman.Wake

open MeasureTheory

/-- The upper triangle of the rational coefficient calculation in
`../karmanhopf/tools/cert2.py`, quad. The dyadics z and w are the stored
nodes and weights, with no claim that they are exact Gauss nodes. -/
noncomputable def gramSquared (z w : Fin 18 → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (i ≤ ·), gramEntry z w i j ^ 2 * (if i = j then 1 else 2)

/-- BLOCKED arithmetic inputs are the local rounding bounds and positivity
of the weights. These are distinct from the stored value of the price.
No accuracy property of the original Gauss quadrature is needed. -/
theorem cylinder_gram (z w : Fin 18 → ℝ) (e m M q : ℝ)
    (rounding : Function.Injective z ∧ 0 < m ∧ (∀ i, m ≤ w i ∧ w i ≤ M) ∧
      ∃ f r a b c d : ℝ,
        gramSquared z w ≤ 1.00000000000001 * f ∧
        Real.sqrt f ≤ 1.00000000000001 * r ∧
        1.00000000000099 * r ≤ 1.00000000000001 * e ∧
        2 * M + e ≤ 1.00000000000001 * a ∧
        e * a ≤ 1.00000000000001 * b ∧
        (0 < c ∧ c ≤ 1.00000000000001 * m ^ 2) ∧
        b / c ≤ 1.00000000000001 * d ∧
        1.00000000000099 * d ≤ 1.00000000000001 * q) :
    Function.Injective z ∧
      (∀ i j, gramEntry z w i j = (∫ t in Set.Icc (0 : ℝ) 1, (Lagrange.basis Finset.univ z i).eval t *
      (Lagrange.basis Finset.univ z j).eval t) - if i = j then w i else 0) ∧
      0 ≤ e ∧ 0 < m ∧ m ≤ M ∧ (∀ i, m ≤ w i) ∧
      (∑ i, ∑ j, gramEntry z w i j ^ 2) ≤ e ^ 2 ∧
      e * (2 * M + e) / m ^ 2 ≤ q := by
  obtain ⟨hz,hm,hw,f,r,a,b,c,d,hf,hr,he,ha,hb,hc,hd,hq⟩ := rounding
  have hM := (hw 0).1.trans (hw 0).2
  have hsq : (∑ i, ∑ j, gramEntry z w i j ^ 2) = gramSquared z w :=
    gram_sym_sum _ (gram_symmetry z w hz)
  have hn : 0 ≤ gramSquared z w := by
    rw [← hsq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨he',hA⟩ := gram_inflate _ f r e hn hf hr he
  exact ⟨hz,gram_entry z w hz,he',hm,hM,fun i => (hw i).1,hsq.le.trans hA,
    gram_last e m M a b c d q he' hm hM ha hb hc hd hq⟩

#print axioms cylinder_gram

end Karman.Wake
