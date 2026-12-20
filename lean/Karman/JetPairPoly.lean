import Karman.JetRound
import Karman.JetStress

/-! # Polynomial remainder for perturbed direct and adjoint pairings -/

namespace Karman.Wake.JetData

theorem jet_pair_poly {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s t y : ℂ} {S D G : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D) (k : ℕ)
    (R dR V dV : ℕ → E)
    (hR : ∀ i ∈ Finset.range 13, ‖R i‖ ≤ rr k i ∧ ‖dR i‖ ≤ dr k i)
    (hV : ∀ j ∈ Finset.range 6, ‖V j‖ ≤ vv (1 - k) j ∧ ‖dV j‖ ≤ dv (1 - k) j)
    (hp : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖(if k = 0 then inner ℂ (V j) (R i) else inner ℂ (R i) (V j)) - pairing k i j‖ ≤
        0.00000001 * rr k i * vv (1 - k) j + 1 / 10 ^ 135)
    (hr : ‖y - (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
      (if k = 0 then inner ℂ (V j + dV j) (R i + dR i) else inner ℂ (R i + dR i) (V j + dV j)) *
        monoC s t i * monoC s t j)‖ ≤ flow S D G) :
    ‖y - (pairing k 0 2 + pairing k 2 0) * t‖ ≤ poly S D k + flow S D G := by
  refine jet_poly_flow hs ht k (fun i j =>
    if k = 0 then inner ℂ (V j + dV j) (R i + dR i) else inner ℂ (R i + dR i) (V j + dV j)) ?_ hr
  intro i hi j hj
  obtain ⟨hRi, hdRi⟩ := hR i hi
  obtain ⟨hVj, hdVj⟩ := hV j hj
  have hround := hp i hi j hj
  by_cases hk : k = 0
  · simp only [if_pos hk] at hround ⊢
    exact pair_allowance k i j _ _ _ _ hRi hVj hdRi hdVj hround
  · simp only [if_neg hk] at hround ⊢
    exact pair_allowance_adjoint k i j _ _ _ _ hRi hVj hdRi hdVj hround

#print axioms jet_pair_poly

end Karman.Wake.JetData
