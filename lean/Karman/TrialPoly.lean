import Karman.JetPoly
import Mathlib.Analysis.Complex.Basic

namespace Karman.Wake

open JetData

/-- For fixed `s` in the unit disc, the six trial terms give a quadratic in `t`
whose constant term dominates the other two coefficients. -/
theorem trial_poly {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : ℕ → E) (a : ℕ → ℝ) (b : ℝ) (s : ℂ) (hs : ‖s‖ ≤ 1)
    (hi : ∀ j ∈ Finset.range 6, ‖V j‖ ≤ a j) (hl : b ≤ ‖V 0‖)
    (hp : a 2 + a 4 + a 5 < b - (a 1 + a 3)) :
    let U := fun t : ℂ => ∑ i ∈ Finset.range 6, monoC s t i • V i
    b - (a 1 + a 3) ≤ ‖U 0‖ ∧ ∃ v w : E,
      (∀ t : ℂ, U t = U 0 + t • v + t ^ 2 • w) ∧ ‖v‖ + ‖w‖ < ‖U 0‖ := by
  intro U
  have hU (t : ℂ) : U t = V 0 + (s • V 1 + s ^ 2 • V 3) +
      t • (V 2 + s • V 4) + t ^ 2 • V 5 := by
    simp [U, Finset.sum_range_succ, monoC, degree, smul_add, smul_smul, mul_comm t s]
    simp only [← add_assoc]
    rw [add_right_comm _ (t • V 2) (s ^ 2 • V 3)]
  have hzero : U 0 = V 0 + (s • V 1 + s ^ 2 • V 3) := by simp [hU]
  have hscale (j : ℕ) (hj : j ∈ Finset.range 6) {z : ℂ} (hz : ‖z‖ ≤ 1) :
      ‖z • V j‖ ≤ a j := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hi j hj)
  have hs₂ : ‖s ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hs
  have h0 : b - (a 1 + a 3) ≤ ‖U 0‖ := by
    rw [hzero]
    have h := (norm_add_le _ _).trans (add_le_add (hscale 1 (by decide) hs)
      (hscale 3 (by decide) hs₂))
    exact (sub_le_sub hl h).trans (norm_sub_le_norm_add _ _)
  refine ⟨h0, V 2 + s • V 4, V 5, ?_, ?_⟩
  · intro t
    rw [hU t, hzero]
  · have hv := (norm_add_le _ _).trans (add_le_add (hi 2 (by decide)) (hscale 4 (by decide) hs))
    exact (add_le_add hv (hi 5 (by decide))).trans_lt (hp.trans_le h0)

#print axioms trial_poly

end Karman.Wake
