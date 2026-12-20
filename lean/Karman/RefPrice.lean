import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

namespace Karman.Wake

/-- Transfer the residual bound for a trial to its unit reference vector. -/
theorem ref_price {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (u v w r : E) (c : ℂ) (low x y z p : ℝ)
    (hl : 0 < low) (hv : low ≤ ‖v‖) (hu : v = c • u) (hn : ‖u‖ = 1)
    (hr : ‖w‖ ≤ x) (he : ‖r - w‖ ≤ y) (hm : ‖T v - r‖ ≤ z)
    (hp : (x + y + z) / low * 1.00000001 * 1.00000001 < p) :
    ‖T u‖ ≤ p := by
  have hr' := (norm_le_norm_add_norm_sub' r w).trans (add_le_add hr he)
  have ht := (norm_le_norm_add_norm_sub' (T v) r).trans (add_le_add hr' hm)
  rw [hu, norm_smul, hn, mul_one] at hv
  rw [hu, map_smul, norm_smul] at ht
  have h : ‖T u‖ ≤ (x + y + z) / low :=
    (le_div_iff₀' hl).mpr ((mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans ht)
  have pad {a : ℝ} (ha : ‖T u‖ ≤ a) : ‖T u‖ ≤ a * 1.00000001 :=
    ha.trans (le_mul_of_one_le_right ((norm_nonneg _).trans ha) (by norm_num))
  exact (pad (pad h)).trans hp.le

#print axioms ref_price

end Karman.Wake
