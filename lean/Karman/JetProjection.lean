import Karman.JetOrder
import Karman.JetPairProj
import Karman.JetTrial
import Karman.CheckTrial

namespace Karman.Wake
open JetData

/-- The same feature embedding is used in both orders of the pairing.
The computed samples are distinct from the exact velocity and stress features. -/
theorem jet_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R V : ℕ → ℕ → E)
    {Feature : Type} [NormedAddCommGroup Feature] [InnerProductSpace ℂ Feature]
    (em : E →ₗᵢ[ℂ] Feature) (rT r₀ v₀ : ℕ → ℕ → Feature)
    (hStress : ∀ k ≤ 1, ∀ i ∈ Finset.range 13,
      (∀ u, inner ℂ u (R k i) = inner ℂ (em u) (rT k i)) ∧
      ‖r₀ k i‖ ≤ 1.00000001 * rr k i ∧ ‖rT k i - r₀ k i‖ ≤ 1.00000001 * dr k i)
    (hTrial : ∀ k ≤ 1, ∀ i ∈ Finset.range 6,
      ‖v₀ k i‖ ≤ 1.00000001 * vv k i ∧ ‖em (V k i) - v₀ k i‖ ≤ 1.00000001 * dv k i)
    (hBase : ∀ k ≤ 1, vv k 0 ≤ 1.000000001 * ‖v₀ k 0‖ ∧ dv k 0 ≤ vv k 0 / 4)
    (hGrid : ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖(if k = 0 then inner ℂ (v₀ (1-k) j) (r₀ k i) else inner ℂ (r₀ k i) (v₀ (1-k) j)) -
        pairing k i j‖ ≤ 0.00000001 * rr k i * vv (1-k) j + 1 / 10 ^ 135) :
    (∀ a ≤ 1, ∀ i ∈ Finset.range 13, ‖R a i‖ ≤ up * (rr a i + dr a i)) ∧
    (∀ a ≤ 1, ∀ i ∈ Finset.range 6, ‖V a i‖ ≤ checkV a i) ∧
    (∀ a ≤ 1, checkBase a ≤ ‖V a 0‖) ∧
    (∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖(if k = 0 then inner ℂ (V (1-k) j) (R k i) else inner ℂ (R k i) (V (1-k) j)) -
        pairing k i j‖ ≤ allowance k i j) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk i hi
    obtain ⟨h,hr,hd⟩ := hStress k hk i hi
    have h' := (jet_pair_proj em _ 0 _ h).1.trans (jet_trial _ _ _ _ hr hd)
    have nn := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h') (by norm_num)
    rw [mul_comm up]
    exact h'.trans (mul_le_mul_of_nonneg_left (by norm_num [up]) nn)
  · intro k hk i hi
    obtain ⟨h,he⟩ := hTrial k hk i hi
    rw [← em.norm_map]
    exact jet_trial _ _ _ _ h he
  · intro k hk
    obtain ⟨hv,hs⟩ := hBase k hk
    rw [← em.norm_map]
    exact jet_trial_base _ _ _ _ hv (hTrial k hk 0 (by decide)).2 hs
  · intro k hk i hi j hj
    obtain ⟨h,hr,hd⟩ := hStress k hk i hi
    obtain ⟨hv,he⟩ := hTrial (1-k) (Nat.sub_le _ _) j hj
    obtain ⟨_,h₁,h₂⟩ := jet_pair_proj em _ (V (1-k) j) _ h
    rw [h₁,h₂]
    exact jet_order _ _ _ _ _ _ _ hr hv hd he (hGrid k hk i hi j hj)

#print axioms jet_projection
end Karman.Wake
