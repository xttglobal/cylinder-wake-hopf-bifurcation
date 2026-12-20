import Karman.CompactCell
import Karman.CompactSwap
import Karman.CompactWeight

namespace Karman.Wake

/-- Sum the compact cell estimates and charge each basis index its global
second- and first-derivative bounds. -/
theorem compact_global {E ι κ : Type} [NormedAddCommGroup E] [Fintype ι] [Fintype κ]
    (s : ι → Finset κ) (p q x y : ι → κ → E) (k : ℝ) (hk : k ≤ 0.035)
    (hs : ∀ c, (s c).card ≤ 64)
    (hz : ∀ c i, i ∉ s c → p c i = 0 ∧ q c i = 0 ∧ x c i = 0 ∧ y c i = 0)
    (P Q X Y d : κ → ℝ)
    (hp : ∀ i, (∑ c, ‖p c i‖^2) ≤ d i ^ 2 * P i)
    (hq : ∀ i, (∑ c, ‖q c i‖^2) ≤ d i ^ 2 * Q i)
    (hx : ∀ i, (∑ c, ‖x c i‖^2) ≤ d i ^ 2 * X i)
    (hy : ∀ i, (∑ c, ‖y c i‖^2) ≤ d i ^ 2 * Y i) :
    (∑ c, (‖(∑ i ∈ s c, p c i) + (∑ i ∈ s c, q c i)‖ ^ 2 +
      k * (‖∑ i ∈ s c, x c i‖ ^ 2 + ‖∑ i ∈ s c, y c i‖ ^ 2))) ≤
    ∑ i, d i ^ 2 * (64 * (2 * (P i + Q i) + 0.035 * (X i + Y i))) := by
  have hswap := compact_swap s (fun c i => ‖p c i‖^2) (fun c i => ‖q c i‖^2)
      (fun c i => ‖x c i‖^2) (fun c i => ‖y c i‖^2) (by
        intro c i hi
        obtain ⟨hp0, hq0, hx0, hy0⟩ := hz c i hi
        simp [hp0, hq0, hx0, hy0])
  refine le_trans ?_ (hswap.trans_le ?_)
  · exact Finset.sum_le_sum fun c _ =>
      compact_cell (s c) (hs c) (p c) (q c) (x c) (y c) k hk
  · exact Finset.sum_le_sum fun i _ =>
      compact_weight (fun c => ‖p c i‖^2) (fun c => ‖q c i‖^2)
        (fun c => ‖x c i‖^2) (fun c => ‖y c i‖^2)
        (P i) (Q i) (X i) (Y i) (d i) (hp i) (hq i) (hx i) (hy i)

#print axioms compact_global

end Karman.Wake
