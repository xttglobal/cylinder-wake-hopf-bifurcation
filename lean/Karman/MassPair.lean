import Karman.MassFactor
import Karman.MassPrice

namespace Karman.Wake

/-- The signed and absolute mass sums may accumulate different rounding factors
for each term. The rounded absolute sum still controls the signed error. -/
theorem mass_pair {ι : Type} [Fintype ι] (t : ι → ℝ) (val total : ℝ)
    (data : ∃ (n m : ι → ℕ) (f : ∀ i, Fin (n i) → ℝ) (g : ∀ i, Fin (m i) → ℝ),
      (∀ i, n i ≤ 4000000 ∧ m i ≤ 4000000) ∧
      (∀ i j, |f i j - 1| ≤ 1/10^15) ∧ (∀ i j, |g i j - 1| ≤ 1/10^15) ∧
      val = (∑ i, t i * ∏ j, f i j) ∧ total = (∑ i, |t i| * ∏ j, g i j)) :
    |(∑ i, t i) - val| ≤ 0.00000001 * total := by
  obtain ⟨n, m, f, g, hnm, hf, hg, rfl, rfl⟩ := data
  exact mass_price t (fun i => ∏ j, f i j) (fun i => ∏ j, g i j)
    (fun i => mass_factor (n i) (hnm i).1 (f i) (hf i))
    (fun i => mass_factor (m i) (hnm i).2 (g i) (hg i))

#print axioms mass_pair

end Karman.Wake
