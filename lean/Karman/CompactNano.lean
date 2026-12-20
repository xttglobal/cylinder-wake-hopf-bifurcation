import Karman.CompactAcc
import Karman.CompactCoef
import Karman.CompactFloat

namespace Karman.Wake

/-- Componentwise coefficient bounds and a pairwise accumulation certificate
give the weighted squared error bound for a compressed reference coefficient. -/
theorem compact_nano {ι : Type} [Fintype ι] (a b : ι → ℂ) (W : ι → ℝ) (u : ℝ)
    (data : ∃ (x y w : ι → ℝ) (v : ℕ → ι → ℝ) (n : ℕ) (s : ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, W i ≤ 1.000000000001 * w i) ∧
      (∀ i, |(a i).re - (b i).re| ≤ 1.0000000000001 * x i) ∧
      (∀ i, |(a i).im - (b i).im| ≤ 1.0000000000001 * y i) ∧
      n ≤ 1000000 ∧ (∀ l i, 0 ≤ v l i) ∧ (∑ i, v n i) = s ∧
      (∀ i, w i * (x i ^ 2 + y i ^ 2) ≤ 1.000000000001 * v 0 i) ∧
      (∀ l < n, ∃ i j, i ≠ j ∧
        0.999999999999999 * (v l i + v l j) ≤ v (l+1) i + v (l+1) j ∧
        ∀ k, k ≠ i → k ≠ j → v l k = v (l+1) k) ∧ 1.0000009 * s ≤ u) :
    (∑ i, ‖a i - b i‖ ^ 2 * W i) ≤ u := by
  obtain ⟨x, y, w, v, n, s, hw, hW, hx, hy, hn, hv, hs, ht, hstep, hu⟩ := data
  exact compact_float (fun i => ‖a i - b i‖) W x y w s u hw hW
    (fun i => compact_coef (a i) (b i) (x i) (y i) (hx i) (hy i))
    (compact_acc (fun i => w i * (x i ^ 2 + y i ^ 2)) v n s hn hv hs ht hstep) hu

#print axioms compact_nano

end Karman.Wake
