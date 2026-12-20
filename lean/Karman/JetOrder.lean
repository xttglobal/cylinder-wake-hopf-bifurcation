import Karman.JetFeatures
import Karman.JetPoly

/-! # Pairing allowance in the direct and adjoint orders -/

namespace Karman.Wake

open JetData

/-- Conjugating the adjoint pairing preserves the error and lets both orders
use the same perturbation bound. -/
theorem jet_order {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (r v r₀ v₀ : F) (k i j : ℕ)
    (hr : ‖r₀‖ ≤ 1.00000001 * rr k i)
    (hv : ‖v₀‖ ≤ 1.00000001 * vv (1-k) j)
    (hd : ‖r - r₀‖ ≤ 1.00000001 * dr k i)
    (he : ‖v - v₀‖ ≤ 1.00000001 * dv (1-k) j)
    (hp : ‖(if k = 0 then inner ℂ v₀ r₀ else inner ℂ r₀ v₀) - pairing k i j‖ ≤
      0.00000001 * rr k i * vv (1-k) j + 1 / 10 ^ 135) :
    ‖(if k = 0 then inner ℂ v r else inner ℂ r v) - pairing k i j‖ ≤ allowance k i j := by
  by_cases hk : k = 0
  · rw [if_pos hk] at hp ⊢
    exact jet_features r v r₀ v₀ _ _ _ _ _ hr hv hd he hp
  rw [if_neg hk, ← Complex.norm_conj, map_sub, inner_conj_symm] at hp ⊢
  exact jet_features r v r₀ v₀ _ _ _ _ _ hr hv hd he hp

#print axioms jet_order

end Karman.Wake
