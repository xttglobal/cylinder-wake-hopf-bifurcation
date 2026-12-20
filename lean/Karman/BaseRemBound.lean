import Karman.BaseRemOp

/-!
# The pointwise bound on the base remainder used by `BaseRem`

From `BaseExtraCertified` and the second-order Schwarz gain: on the trial supports, for |z − λ_c| ≤ S·H0 with
S ≤ .6251, ‖β′_z(x)‖₂ ≤ `nonlinear S` / λ_c (`notes/lean/baserem-plan.md`, step 2).
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open JetData (nonlinear)

theorem betaM_bound (hBX : BaseExtraCertified) {S : ℝ} (hS1 : S ≤ 0.6251) {z : ℂ}
    (hz : ‖(z - (LC : ℂ)) / (H0 : ℂ)‖ ≤ S) :
    ∀ᵐ x ∂(volume : Measure Point), x ∈ Ω → radius x < Real.exp TrialStream.ξL →
      ‖betaM z x 0‖ ^ 2 + ‖betaM z x 1‖ ^ 2 ≤ (nonlinear S / LC) ^ 2 := by
  have hH0 : (0 : ℝ) < H0 := by norm_num [H0]
  have hLC := LC_pos'
  have hnH : ‖(H0 : ℂ)‖ = H0 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH0]
  have hzS : ‖z - (LC : ℂ)‖ ≤ S * H0 := by
    rw [norm_div, hnH, div_le_iff₀ hH0] at hz; exact hz
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hz
  have hzb : z ∈ closedBall (LC : ℂ) 0.04 := by
    rw [mem_closedBall, dist_eq_norm]
    refine hzS.trans ?_
    have : S * H0 ≤ 0.6251 * H0 := mul_le_mul_of_nonneg_right hS1 hH0.le
    refine this.trans ?_
    norm_num [H0]
  filter_upwards [baseExtra_gain hBX, betaM_ae z] with x hx he hΩ hr
  have h1 := hx hΩ hr z hzb
  rw [← he] at h1
  have hq : (‖z - (LC : ℂ)‖ / 0.04) ^ 2 ≤ (S * H0 / 0.04) ^ 2 := by
    have := div_le_div_of_nonneg_right hzS (by norm_num : (0 : ℝ) ≤ 0.04)
    exact pow_le_pow_left₀ (by positivity) this 2
  have h2 : LC * vnorm (betaM z x) ≤ nonlinear S := by
    refine h1.trans ?_
    unfold nonlinear
    have : (0.0000143496 : ℝ) ≤ 0.000025 := by norm_num
    exact mul_le_mul this hq (by positivity) (by norm_num)
  have h3 : vnorm (betaM z x) ≤ nonlinear S / LC := by
    rw [le_div_iff₀ hLC, mul_comm]; exact h2
  rw [← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nonneg _) h3 2

end Karman.Wake

#print axioms Karman.Wake.betaM_bound
