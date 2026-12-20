import Karman.CheckTrial
import Karman.StreamLines

namespace Karman.Wake

open JetData

/-- The two trial checks yield quadratics dominated by their constant terms
along the reference directions of the pencil. -/
theorem trial_axes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : StreamPencil E) (V : ℕ → ℕ → E) (s : ℂ) (hs : ‖s‖ ≤ 1)
    (hv : ∀ k ≤ 1, ∀ i ∈ Finset.range 6, ‖V k i‖ ≤ checkV k i)
    (hb : ∀ k ≤ 1, checkBase k ≤ ‖V k 0‖)
    (hl : ∀ k ≤ 1, 0.98 * 1.00000001 < checkLow k)
    (hp : ∀ k ≤ 1, checkV k 2 + checkV k 4 + checkV k 5 < checkLow k * 0.99)
    (hu : ∀ t : ℂ, A.U t = ∑ i ∈ Finset.range 6, monoC s t i • V 0 i)
    (hz : ∀ t : ℂ, A.Z t = ∑ i ∈ Finset.range 6, monoC (star s) t i • V 1 i)
    (hr : ∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) :
    0.98 ≤ ‖A.U 0‖ ∧ 0.98 ≤ ‖A.Z 0‖ ∧
    ∃ (r q : ℂ) (v w y z : E),
        (∀ t : ℂ, A.U t = r • A.u + t • v + t^2 • w) ∧ ‖v‖ + ‖w‖ < ‖r • A.u‖ ∧
        (∀ t : ℂ, A.Z t = q • A.z + t • y + t^2 • z) ∧ ‖y‖ + ‖z‖ < ‖q • A.z‖ := by
  have h0 : 0 ≤ (1 : ℕ) := Nat.zero_le _
  obtain ⟨hu0, v, w, hU, hvw⟩ := check_trial 0 (V 0) s A.U hs
    (hv 0 h0) (hb 0 h0) (hl 0 h0) (hp 0 h0) hu
  obtain ⟨hz0, y, z, hZ, hyz⟩ := check_trial 1 (V 1) (star s) A.Z ((norm_star s).le.trans hs)
    (hv 1 le_rfl) (hb 1 le_rfl) (hl 1 le_rfl) (hp 1 le_rfl) hz
  obtain ⟨r, q, hr, hq⟩ := hr
  refine ⟨hu0, hz0, r, q, v, w, y, z, ?_⟩
  rw [← hr, ← hq]
  exact ⟨hU, hvw, hZ, hyz⟩

#print axioms trial_axes

end Karman.Wake
