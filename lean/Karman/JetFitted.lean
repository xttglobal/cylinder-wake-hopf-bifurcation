import Karman.JetAggregate
import Karman.JetExpand
import Karman.PairPoly

/-! # Bounds from a common pair of trial and stress tables -/

namespace Karman.Wake
open JetData

/-- Use the same coefficients for the two orientations of the scalar pairing
and for the approximation that retains every direct coefficient. -/
theorem fitted_bounds {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R V : ℕ → ℕ → E)
    (hR : ∀ a ≤ 1, ∀ i ∈ Finset.range 13, ‖R a i‖ ≤ up * (rr a i + dr a i))
    (hV : ∀ a ≤ 1, ∀ j ∈ Finset.range 6, ‖V a j‖ ≤ up * (vv a j + dv a j))
    (hp : ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖(if k = 0 then inner ℂ (V (1-k) j) (R k i) else inner ℂ (R k i) (V (1-k) j)) -
        pairing k i j‖ ≤ allowance k i j)
    (L : E →L[ℂ] E) (U Z : E) (s t : ℂ) (S D G : ℝ)
    (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D) (hS : S ≤ 1)
    (htr : U = ∑ j ∈ Finset.range 6, monoC s t j • V 0 j ∧
        Z = ∑ j ∈ Finset.range 6, monoC (star s) (star t) j • V 1 j)
    (hb : ‖L U - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i‖ ≤
          LC * G * weight 0 + outer * weight 6 + nonlinear S * weight 4 + tail S * ‖U‖ ∧
        ‖ContinuousLinearMap.adjoint L Z -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • R 1 i‖ ≤
          (LC * G * weight 1 + outer * weight 7 + nonlinear S * ‖Z‖) / 0.186 + tail S * ‖Z‖ ∧
        ‖inner ℂ Z (L U - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i)‖ ≤ flow S D G ∧
        ‖inner ℂ (ContinuousLinearMap.adjoint L Z -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • R 1 i) U‖ ≤ flow S D G) :
    ‖L U‖ ≤ direct S D G ∧ ‖ContinuousLinearMap.adjoint L Z‖ ≤ JetData.adjoint S D G ∧
    (∀ k ≤ 1, ‖inner ℂ Z (L U) - (pairing k 0 2 + pairing k 2 0) * t‖ ≤
      poly S D k + flow S D G) ∧
    (S = 0.028 → D = 1 → G = 0.00000001437 →
      ‖inner ℂ Z (L U) - pairModel s t‖ ≤ poly S D 0 - pairDiscard + flow S D G) := by
  rcases htr with ⟨rfl,rfl⟩
  obtain ⟨hd,he,hr,hq⟩ := hb
  have ht₀ := jet_tail_nonneg ((norm_nonneg _).trans hs) hS
  have hs' : ‖star s‖ ≤ S := (norm_star _).le.trans hs
  have ht' : ‖star t‖ ≤ D := (norm_star _).le.trans ht
  refine ⟨residual_direct hs ht (R 0) (V 0) _ (hR 0 (by decide)) (hV 0 (by decide)) ht₀ hd,
    residual_adjoint hs' ht' (R 1) (V 1) _ (hR 1 le_rfl) (hV 1 le_rfl) ht₀ he, ?_, ?_⟩
  · intro k hk
    refine jet_poly_flow hs ht k _ (hp k hk) ?_
    rw [jet_expand L s t V R k hk]
    split
    · exact hr
    · exact hq
  · rintro rfl rfl rfl
    refine pair_poly s t _ hs ht _ (hp 0 (by decide)) ?_
    rw [jet_expand L s t V R 0 (by decide), if_pos rfl]
    exact hr

#print axioms fitted_bounds

end Karman.Wake
