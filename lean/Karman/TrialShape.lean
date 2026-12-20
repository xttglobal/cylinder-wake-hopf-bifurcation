import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic

namespace Karman.Wake

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A quadratic trial is analytic in each translated parameter. On the closed unit
disc its two varying terms together are smaller than its constant term. -/
theorem trial_shape (U : ℂ → E) (u : E) (r : ℂ) (v w : E)
    (h : ∀ t : ℂ, U t = r • u + t • v + t ^ 2 • w)
    (hv : ‖v‖ + ‖w‖ < ‖r • u‖) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    AnalyticAt ℂ (fun x => U (t + x)) 0 ∧ ‖U t - r • u‖ < ‖r • u‖ := by
  constructor
  · have ha : AnalyticAt ℂ (fun x => t + x) 0 := analyticAt_const.add analyticAt_id
    simp only [h]
    exact (analyticAt_const.add (ha.smul analyticAt_const)).add
      ((ha.pow 2).smul analyticAt_const)
  · rw [h t, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hv)
    rw [norm_smul, norm_smul, norm_pow]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ht)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))

/-- Normalizing the constant term gives a single unit vector and scale that work
at every centre in the closed unit disc. -/
theorem trial_normalized (U : ℂ → E) (v w : E)
    (h : ∀ t : ℂ, U t = U 0 + t • v + t ^ 2 • w)
    (hv : ‖v‖ + ‖w‖ < ‖U 0‖) :
    ∃ u : E, ∃ r : ℂ, ‖u‖ = 1 ∧ r • u = U 0 ∧
      ∀ t : ℂ, ‖t‖ ≤ 1 → AnalyticAt ℂ (fun x => U (t + x)) 0 ∧
        ‖U t - r • u‖ < ‖r • u‖ := by
  have hp : 0 < ‖U 0‖ := lt_of_le_of_lt (add_nonneg (norm_nonneg _) (norm_nonneg _)) hv
  let r : ℂ := ‖U 0‖
  let u := r⁻¹ • U 0
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hu : r • u = U 0 := smul_inv_smul₀ hr _
  refine ⟨u, r, norm_smul_inv_norm (norm_pos_iff.mp hp), hu, ?_⟩
  exact trial_shape U u r v w (by rw [hu]; exact h) (by rw [hu]; exact hv)

#print axioms trial_shape
#print axioms trial_normalized

end Karman.Wake
