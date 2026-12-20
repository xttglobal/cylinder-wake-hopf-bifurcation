import Karman.JetPairPoly
import Karman.JetResidual
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Simultaneous residual and pairing bounds for the two trial jets -/

namespace Karman.Wake

open JetData

theorem jet_tail_nonneg {S : ℝ} (hs : 0 ≤ S) (hS : S ≤ 1) : 0 ≤ tail S := by
  have hscale : 0 < H0 ∧ H0 < LC := by
    simp only [H0, LC, Rat.cast_pos, Rat.cast_lt]
    decide +kernel
  have hc := hscale.1.trans hscale.2
  have hx : 0 ≤ S * H0 / LC := div_nonneg (mul_nonneg hs hscale.1.le) hc.le
  have hx' : S * H0 / LC ≤ 1 := by
    rw [div_le_one hc]
    calc
      S * H0 ≤ 1 * H0 := mul_le_mul_of_nonneg_right hS hscale.1.le
      _ ≤ LC := by rw [one_mul]; exact hscale.2.le
  exact div_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr hx')

/-- Combine the perturbed stress and trial bounds on both sides with the
coefficient pairing estimate for the selected side. -/
theorem jet_aggregate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (U Z : E) {s t : ℂ} {S D G : ℝ}
    (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D) (hS : S ≤ 1) (k : ℕ) (hk : k ≤ 1)
    (R dR V dV : ℕ → ℕ → E)
    (hR : ∀ a ≤ 1, ∀ i ∈ Finset.range 13, ‖R a i‖ ≤ rr a i ∧ ‖dR a i‖ ≤ dr a i)
    (hV : ∀ a ≤ 1, ∀ j ∈ Finset.range 6, ‖V a j‖ ≤ vv a j ∧ ‖dV a j‖ ≤ dv a j)
    (hp : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖(if k = 0 then inner ℂ (V (1 - k) j) (R k i) else inner ℂ (R k i) (V (1 - k) j)) -
        pairing k i j‖ ≤ 0.00000001 * rr k i * vv (1 - k) j + 1 / 10 ^ 135)
    (hd : ‖L U - ∑ i ∈ Finset.range 13, monoC s t i • (R 0 i + dR 0 i)‖ ≤
      LC * G * weight 0 + outer * weight 6 + nonlinear S * weight 4 +
        tail S * ‖∑ i ∈ Finset.range 6, monoC s t i • (V 0 i + dV 0 i)‖)
    (he : ‖ContinuousLinearMap.adjoint L Z -
        ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • (R 1 i + dR 1 i)‖ ≤
      (LC * G * weight 1 + outer * weight 7 +
        nonlinear S * ‖∑ i ∈ Finset.range 6, monoC (star s) (star t) i • (V 1 i + dV 1 i)‖) / 0.186 +
        tail S * ‖∑ i ∈ Finset.range 6, monoC (star s) (star t) i • (V 1 i + dV 1 i)‖)
    (hr : ‖inner ℂ Z (L U) - (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
      (if k = 0 then inner ℂ (V (1 - k) j + dV (1 - k) j) (R k i + dR k i)
        else inner ℂ (R k i + dR k i) (V (1 - k) j + dV (1 - k) j)) *
        monoC s t i * monoC s t j)‖ ≤ flow S D G) :
    ‖L U‖ ≤ direct S D G ∧ ‖ContinuousLinearMap.adjoint L Z‖ ≤ adjoint S D G ∧
    ‖inner ℂ Z (L U) - (pairing k 0 2 + pairing k 2 0) * t‖ ≤ poly S D k + flow S D G := by
  have htail := jet_tail_nonneg ((norm_nonneg _).trans hs) hS
  have ha : ∀ a ≤ 1, ∀ i ∈ Finset.range 13, ‖R a i + dR a i‖ ≤ up * (rr a i + dr a i) := by
    intro a ha i hi
    obtain ⟨h, h'⟩ := hR a ha i hi
    refine ((norm_add_le _ _).trans (add_le_add h h')).trans ?_
    exact le_mul_of_one_le_left (add_nonneg ((norm_nonneg _).trans h) ((norm_nonneg _).trans h'))
      (by norm_num [up])
  have hb : ∀ a ≤ 1, ∀ i ∈ Finset.range 6, ‖V a i + dV a i‖ ≤ up * (vv a i + dv a i) := by
    intro a ha i hi
    obtain ⟨h, h'⟩ := hV a ha i hi
    refine ((norm_add_le _ _).trans (add_le_add h h')).trans ?_
    exact le_mul_of_one_le_left (add_nonneg ((norm_nonneg _).trans h) ((norm_nonneg _).trans h'))
      (by norm_num [up])
  exact ⟨residual_direct hs ht (fun i => R 0 i + dR 0 i) (fun i => V 0 i + dV 0 i)
      (L U) (ha 0 (Nat.zero_le _)) (hb 0 (Nat.zero_le _)) htail hd,
    residual_adjoint ((norm_star s).le.trans hs) ((norm_star t).le.trans ht)
      (fun i => R 1 i + dR 1 i) (fun i => V 1 i + dV 1 i)
      (ContinuousLinearMap.adjoint L Z) (ha 1 le_rfl) (hb 1 le_rfl) htail he,
    jet_pair_poly hs ht k (R k) (dR k) (V (1 - k)) (dV (1 - k))
      (hR k hk) (hV (1 - k) (Nat.sub_le 1 k)) hp hr⟩

#print axioms jet_tail_nonneg
#print axioms jet_aggregate

end Karman.Wake

