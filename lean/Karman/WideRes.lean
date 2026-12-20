import Karman.CheckTrial
import Karman.JetAxisNorm
import Karman.RefPrice

/-! # Residual estimates on the closed unit bidisc and its reference axis -/

noncomputable section
namespace Karman.Wake

open JetData

def checkR (k i : ℕ) := (rr k i + dr k i) * 1.00000001

def refCheck (k : ℕ) (e m : ℝ) :=
  ((∑ i ∈ Finset.range 13, if (degree i).2 = 0 then checkR k i else 0) + e + m) /
    checkLow k * 1.00000001 * 1.00000001

def totalCheck (k : ℕ) (e : ℝ) :=
  ((∑ i ∈ Finset.range 13, checkR k i) + e) * 1.00000001 * 1.00000001

/-- Bound the residuals of the unit reference vector and the full trial. -/
theorem wide_res {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (R : ℕ → E) (s t : ℂ) (U : ℂ → E) (L L₀ : E →L[ℂ] E) (u : E)
    (e m p q : ℝ) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hr : ∀ i ∈ Finset.range 13, ‖R i‖ ≤ checkR k i)
    (hl : 0.98 * 1.00000001 < checkLow k) (hb : checkLow k ≤ ‖U 0‖)
    (hu : ∃ c : ℂ, U 0 = c • u) (hn : ‖u‖ = 1)
    (he : ‖L (U t) - ∑ i ∈ Finset.range 13, monoC s t i • R i‖ ≤ e)
    (h₀ : ‖L₀ (U 0) - ∑ i ∈ Finset.range 13, monoC s 0 i • R i‖ ≤ e)
    (hm : ‖L (U 0) - L₀ (U 0)‖ ≤ m)
    (hp : refCheck k e m < p) (hq : totalCheck k e < q) :
    ‖L u‖ ≤ p ∧ ‖L (U t)‖ ≤ q := by
  constructor
  · obtain ⟨c, hc⟩ := hu
    have hpos : 0 < checkLow k := lt_trans (by norm_num) hl
    exact ref_price L u (U 0) _ (L₀ (U 0)) c (checkLow k) _ e m p hpos hb hc hn
      (jet_axis_norm R (checkR k) s hs hr) h₀ hm hp
  · have h := (norm_le_norm_add_norm_sub' (L (U t)) _).trans
      (add_le_add (jet_unit_norm R (checkR k) s t hs ht hr) he)
    have pad {a : ℝ} (ha : ‖L (U t)‖ ≤ a) : ‖L (U t)‖ ≤ a * 1.00000001 :=
      ha.trans (le_mul_of_one_le_right ((norm_nonneg _).trans ha) (by norm_num))
    exact (pad (pad h)).trans hq.le

#print axioms wide_res

end Karman.Wake
