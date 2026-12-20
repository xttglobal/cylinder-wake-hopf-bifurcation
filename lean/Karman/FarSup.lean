import Karman.DeltaPrices
import Karman.FarPriced

namespace Karman.Wake

/-- The observation weight depends on the target. Only its cancellation with
the local row loss and its upper bound by one are needed. -/
theorem local_margin {Q : ℝ} (hQ : 0 ≤ Q) (hq : Q ≤ 0.77) :
    let β := 0.23 / (1 - Q)
    0 < β ∧ β ≤ 1 ∧
    1 / (Box.C : ℝ) ≤ β * (1 - (Q + 0.000000001) * (1 + (Box.slope : ℝ))) := by
  let β := 0.23 / (1 - Q)
  have hn : 0 < 1 - Q := by linarith only [hq]
  have hβ : 0 < β := div_pos (by norm_num) hn
  have hb : β ≤ 1 := (div_le_iff₀ hn).mpr (by linarith only [hq])
  have hcancel : β * (1 - Q) = 0.23 := div_mul_cancel₀ _ hn.ne'
  have hs : 0 ≤ (Box.slope : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have loss := mul_le_mul_of_nonneg_right
    (mul_le_mul hb (show Q + 0.000000001 ≤ 0.770000001 by linarith only [hq])
      (by linarith only [hQ]) zero_le_one) hs
  refine ⟨hβ, hb, ?_⟩
  rw [Box.C, Rat.cast_div, Rat.cast_one, one_div_one_div, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_add, Rat.cast_one, show (Box.q : ℝ) = 0.770000001 by norm_num [Box.q]]
  change _ ≤ β * _
  linarith only [loss, hb, hcancel]

/-- Estimate at targets approaching the essential supremum. The same row
need not maximize the two terms on the right, or attain the supremum. -/
theorem far_sup {D W : ℝ} (hD : 0 ≤ D)
    (h : ∀ t < D, ∃ Q u : ℝ, 0 ≤ Q ∧ Q ≤ 0.77 ∧
      t ≤ u + (Q + 0.000000001) * (1 + (Box.slope : ℝ)) * D ∧
      0.23 / (1 - Q) * u ≤ W) : D ≤ (Box.C : ℝ) * W := by
  have hC : 0 < (Box.C : ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  rw [← div_le_iff₀' hC, div_eq_inv_mul, ← one_div]
  by_contra! bad
  let t := D - (1 / (Box.C : ℝ) * D - W) / 2
  have ht : t < D := by unfold t; linarith only [bad]
  obtain ⟨Q,u,hQ,hq,hu,hw⟩ := h t ht
  obtain ⟨hp,hb,hc⟩ := local_margin hQ hq
  have h₁ := mul_le_mul_of_nonneg_right hc hD
  have h₂ := mul_le_mul_of_nonneg_left hu hp.le
  have h₃ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht.le)
  unfold t at h₂ h₃
  linarith only [h₁, h₂, h₃, hw, bad]

theorem delta_sup {x m a p g r s t D U : ℝ} (ha : 0 ≤ a)
    (hp : p ≤ m) (hg : g ≤ (Box.C : ℝ) * ((Box.slope : ℝ) * m))
    (hs : s ≤ innerE) (ht : t ≤ innerE)
    (he : a ≤ x + (Box.tP : ℝ) * p + (Box.t0 : ℝ) * g)
    (hr : r ≤ (Box.T : ℝ) * p + (Box.T0 : ℝ) * g + (Box.H : ℝ) * (s + t) * a)
    (hU : U ≤ (Box.b : ℝ) * r) (hD : 0 ≤ D)
    (hw : ∀ z < D, ∃ Q u : ℝ, 0 ≤ Q ∧ Q ≤ 0.77 ∧
      z ≤ u + (Q + 0.000000001) * (1 + (Box.slope : ℝ)) * D ∧
      0.23 / (1 - Q) * u ≤ (Box.D : ℝ) * r + (Box.D1 : ℝ) * p +
        (Box.D0 : ℝ) * g + (Box.K : ℝ) * (s + t) * a) :
    ∃ a r : ℝ, a ≤ x + (Box.e : ℝ) * m ∧
      r ≤ ((Box.T + Box.T0 * Box.C * Box.slope) : ℝ) * m + (Box.u : ℝ) * a ∧
      U ≤ (Box.b : ℝ) * r ∧
      D ≤ (Box.C : ℝ) * ((Box.D : ℝ) * r + ((Box.D1 + Box.D0 * Box.C * Box.slope) : ℝ) *
        m + 2 * (Box.K : ℝ) * innerE * a) := by
  have hC : 0 < (Box.C : ℝ) := Rat.cast_pos.mpr (by decide +kernel)
  have rows := delta_prices ha hp hg hs ht he hr le_rfl
  exact ⟨a,r,rows.1,rows.2.1,hU,(far_sup hD hw).trans
    (mul_le_mul_of_nonneg_left rows.2.2 hC.le)⟩

#print axioms local_margin
#print axioms far_sup
#print axioms delta_sup

end Karman.Wake
