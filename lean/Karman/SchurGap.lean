import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Karman.Wake

/-- A large image in the two-column span forces a lower bound on the second
column after projection off the unit vector `z`. -/
theorem schur_gap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] E) (u v z : E) (hu : ‖L u‖ ≤ 0.0128) (hz : ‖inner ℂ z (L v)‖ ≤ 0.0054)
    (hn : ‖z‖ = 1) (hgap : ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ 0.090 ≤ ‖L (a • u + b • v)‖) :
    0.088 < ‖L v - (inner ℂ z (L v)) • z‖ := by
  obtain ⟨a, b, hab, hlarge⟩ := hgap
  have hsum : 0.090 ≤ ‖a‖ * ‖L u‖ + ‖b‖ * ‖L v‖ := by
    rw [map_add, map_smul, map_smul] at hlarge
    simpa only [norm_smul] using hlarge.trans (norm_add_le _ _)
  have hcol : (0.090 : ℝ)^2 ≤ ‖L u‖^2 + ‖L v‖^2 := by
    calc
      _ ≤ (‖a‖ * ‖L u‖ + ‖b‖ * ‖L v‖)^2 := pow_le_pow_left₀ (by norm_num) hsum 2
      _ ≤ (‖a‖ * ‖L u‖ + ‖b‖ * ‖L v‖)^2 + (‖a‖ * ‖L v‖ - ‖b‖ * ‖L u‖)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (‖a‖^2 + ‖b‖^2) * (‖L u‖^2 + ‖L v‖^2) := by ring
      _ = _ := by rw [hab, one_mul]
  have horth : inner ℂ (inner ℂ z (L v) • z) (L v - inner ℂ z (L v) • z) = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    simp
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_comm _ (L v - _), sub_add_cancel, norm_smul, hn, mul_one] at hp
  simp only [← sq] at hp
  apply lt_of_not_ge
  intro hsmall
  linarith only [hcol, hp, pow_le_pow_left₀ (norm_nonneg _) hu 2,
    pow_le_pow_left₀ (norm_nonneg _) hz 2, pow_le_pow_left₀ (norm_nonneg _) hsmall 2]

#print axioms schur_gap

end Karman.Wake
