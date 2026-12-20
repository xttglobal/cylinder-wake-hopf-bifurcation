import Karman.TrialPoly

/-! # Trial coefficient bounds from the jet checks -/

noncomputable section
namespace Karman.Wake

open JetData

def checkV (k i : ℕ) := (vv k i + dv k i) * (1.00000001 : ℝ)

def checkBase (k : ℕ) := (vv k 0 - dv k 0) / (1.00000001 : ℝ)

def checkLow (k : ℕ) := checkBase k - (checkV k 1 + checkV k 3)

/-- The trial check fits within the larger rounding factor of the jet bounds. -/
theorem checkV_le (k i : ℕ) {x : ℝ} (h : 0 ≤ x) (hx : x ≤ checkV k i) :
    x ≤ up * (vv k i + dv k i) := by
  unfold checkV at hx
  have hv := nonneg_of_mul_nonneg_left (h.trans hx) (by norm_num)
  rw [mul_comm up]
  exact hx.trans (mul_le_mul_of_nonneg_left (by norm_num [up]) hv)

/-- The checked margins give a uniform lower bound and dominance of the
constant term in the quadratic trial at each fixed point of the unit disc. -/
theorem check_trial {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (V : ℕ → E) (s : ℂ) (U : ℂ → E) (hs : ‖s‖ ≤ 1)
    (hv : ∀ i ∈ Finset.range 6, ‖V i‖ ≤ checkV k i) (hb : checkBase k ≤ ‖V 0‖)
    (hl : 0.98 * 1.00000001 < checkLow k)
    (hp : checkV k 2 + checkV k 4 + checkV k 5 < checkLow k * 0.99)
    (hu : ∀ t : ℂ, U t = ∑ i ∈ Finset.range 6, monoC s t i • V i) :
    0.98 ≤ ‖U 0‖ ∧ ∃ v w : E, (∀ t : ℂ, U t = U 0 + t • v + t ^ 2 • w) ∧
        ‖v‖ + ‖w‖ < ‖U 0‖ := by
  have hlow : 0.98 ≤ checkLow k := le_trans (by norm_num) hl.le
  have hpos : 0 ≤ checkLow k := le_trans (by norm_num) hlow
  have hdom := hp.trans_le (mul_le_of_le_one_right hpos (by norm_num))
  obtain ⟨h0, hpoly⟩ := trial_poly V (checkV k) (checkBase k) s hs hv hb hdom
  rw [funext hu]
  exact ⟨hlow.trans h0, hpoly⟩

#print axioms checkV_le
#print axioms check_trial

end Karman.Wake
