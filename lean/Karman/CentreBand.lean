import Karman.BandRem
import Karman.CentreForm

/-! # `bandCore` from one statement about the centre operator

`bandCore A` (`BandRem.lean`) asks, for every `t` in the unit disc, for a finite-rank correction (n, B, Λ, f, P, g, m, d)
with the rotated lower form of `A.op t`, the comparison of `A.op t` with `B`, and the factorisation of the rows `Λ`
against `B`. In `paper.tex` §14.1 ("A finite rank correction") `B` is the centre A of (pencil) (λ = λ_c, g = 0,
μ̂ = iω): the lower form and the factorisation are proved once, for the centre, with two reserves l_g = .026,
l_m = .0075 (the table of §14.1, row k = 1, θ = .023), and move to every pencil near the centre through the
comparison. This module makes that the Lean statement:

* `centreCore B`: the rotated lower form of `B` with the reserves .026‖∇w‖² + .0075‖w‖₂², and the factorisation
  (the last two clauses of `bandCore`, with g, m the gradient and mass seminorms). It speaks of `B` alone.
* `centreSplit A B`: `A.op t = B + R₁ + R₂` for every `t` in the unit disc, `R₁` bounded by λ_c·92·4.8e-7 (the steady
  correction inside r < 1600, through the fourth norm) and `R₂` by the comparison constants of `bandCore`.
* `bandCore_of_centre`: the trial clauses (U 0, Z 0 nonzero, their mass weights), `centreSplit` and `centreCore`
  give `bandCore`. The reserves cover the comparison: ‖d‖·.03901/(λ_c − .03901) + .023 ≤ .026 and
  ‖d‖²W²/(4·.023) + ‖d‖·.005668 ≤ .0075 with W = .32·.03901 + λ_c·3.4e-6, ‖d‖ = (1 + δ₁²)^{1/2} ≤ 1.0001.

So the real and frozen families of `bandCore'` (every λ near J, every z near the .014-discs) need one `centreCore`
for one fixed operator, plus `centreSplit` for each pencil, which is a comparison of operators.
-/

noncomputable section
namespace Karman.Wake
open Metric

/-- The gradient seminorm on E₁. -/
abbrev gSemi (v : VK.E₁) : ℝ := ‖VK.γ (rotKappa 1) v‖
/-- The mass seminorm on E₁. -/
abbrev mSemi (v : VK.E₁) : ℝ := ‖VK.ι (rotKappa 1) v‖

/-- The rotation factor d₁ = 1 − iδ₁. -/
abbrev dRot : ℂ := 1 - (rotDelta 1 : ℂ) * Complex.I

/-- **The centre statement at k = 1.** The rotated lower form of `B` with the reserves of §14.1 and the
factorisation of the rows `Λ` against `B`. -/
def centreCore {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St] (B : VK.E₁ →L[ℂ] VK.E₁) : Prop :=
  ∃ (n : ℕ) (Λ : VK.E₁ →L[ℂ] EuclideanSpace ℂ (Fin n))
       (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : VK.E₁ →L[ℂ] St),
    (∀ v, ‖P v‖ ≤ ‖v‖) ∧
    (∀ w, ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 + 0.026 * gSemi w ^ 2 +
        0.0075 * mSemi w ^ 2 ≤ (dRot * inner ℂ w (B w)).re + ‖Λ w‖ ^ 2) ∧
    (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
       (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → VK.E₁)
       (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * mSemi (v x y))^2 ≤
        ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))

/-- **The comparison split.** For every `t` in the unit disc, `A.op t − B = R₁ + R₂` with `R₁` bounded by
λ_c·92·4.8e-7 and `R₂` by the comparison constants of `bandCore` in the gradient and mass seminorms. -/
def centreSplit (A : StreamPencil VK.E₁) (B : VK.E₁ →L[ℂ] VK.E₁) : Prop :=
  ∀ t ∈ closedBall (0:ℂ) 1, ∃ R₁ R₂ : VK.E₁ →L[ℂ] VK.E₁, A.op t = B + R₁ + R₂ ∧
    (∀ v w, ‖inner ℂ w (R₁ v)‖ ≤ LC * 92 * 0.00000048 * ‖v‖ * ‖w‖) ∧
    (∀ v w, ‖inner ℂ w (R₂ v)‖ ≤ 0.03901 / (LC - 0.03901) * gSemi v * gSemi w +
      (0.32 * 0.03901 + LC * 0.0000034) * mSemi v * gSemi w + 0.005668 * mSemi v * mSemi w)

lemma norm_dRot_sq : ‖dRot‖ ^ 2 = 1 + rotDelta 1 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [dRot]
  ring

lemma norm_dRot_le : ‖dRot‖ ≤ 1.0001 := by
  have h := norm_dRot_sq
  have h2 : ‖dRot‖ ^ 2 ≤ 1.0001 ^ 2 := by
    rw [h]; norm_num [rotDelta]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h2

lemma mSemi_le (v : VK.E₁) : mSemi v ≤ ‖v‖ / 0.186 := by
  have h := VK.norm_ι_le (rotKappa 1) v
  have hs : (0.186 : ℝ) ≤ Real.sqrt (rotKappa 1) :=
    Real.le_sqrt_of_sq_le (by norm_num [rotKappa])
  refine h.trans ?_
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hs

lemma LC_gt : (23.46 : ℝ) < LC ∧ LC < 23.47 := by
  constructor <;> norm_num [LC]

/-- The two reserve inequalities of §14.1 at k = 1. -/
lemma reserves_k1 :
    ‖dRot‖ * (0.03901 / (LC - 0.03901)) + 0.023 ≤ 0.026 ∧
    ‖dRot‖ ^ 2 * (0.32 * 0.03901 + LC * 0.0000034) ^ 2 / (4 * 0.023) + ‖dRot‖ * 0.005668 ≤ 0.0075 := by
  have hd := norm_dRot_le
  have hd0 := norm_nonneg dRot
  obtain ⟨h1, h2⟩ := LC_gt
  have hD : 0.03901 / (LC - 0.03901) ≤ 0.03901 / (23.46 - 0.03901) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hW0 : 0 ≤ 0.32 * 0.03901 + LC * 0.0000034 := by nlinarith
  have hW : 0.32 * 0.03901 + LC * 0.0000034 ≤ 0.32 * 0.03901 + 23.47 * 0.0000034 := by nlinarith
  have hW2 : (0.32 * 0.03901 + LC * 0.0000034) ^ 2 ≤ (0.32 * 0.03901 + 23.47 * 0.0000034) ^ 2 :=
    pow_le_pow_left₀ hW0 hW 2
  have hd2 : ‖dRot‖ ^ 2 ≤ 1.0001 ^ 2 := pow_le_pow_left₀ hd0 hd 2
  constructor
  · have hD0 : 0 ≤ 0.03901 / (LC - 0.03901) := div_nonneg (by norm_num) (by linarith)
    calc ‖dRot‖ * (0.03901 / (LC - 0.03901)) + 0.023
        ≤ 1.0001 * (0.03901 / (23.46 - 0.03901)) + 0.023 := by gcongr
      _ ≤ 0.026 := by norm_num
  · calc ‖dRot‖ ^ 2 * (0.32 * 0.03901 + LC * 0.0000034) ^ 2 / (4 * 0.023) + ‖dRot‖ * 0.005668
        ≤ 1.0001 ^ 2 * (0.32 * 0.03901 + 23.47 * 0.0000034) ^ 2 / (4 * 0.023) + 1.0001 * 0.005668 := by
          gcongr
      _ ≤ 0.0075 := by norm_num

/-- **`bandCore` from the centre.** -/
theorem bandCore_of_centre {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (A : StreamPencil VK.E₁) (B : VK.E₁ →L[ℂ] VK.E₁)
    (hU : A.U 0 ≠ 0) (hZ : A.Z 0 ≠ 0)
    (hwU : ‖VK.ι (rotKappa 1) (A.U 0)‖ ≤ chainWeightU) (hwZ : ‖VK.ι (rotKappa 1) (A.Z 0)‖ ≤ chainWeightZ)
    (hs : centreSplit A B) (hc : centreCore (St := St) B) : bandCore (St := St) A := by
  refine ⟨hU, hZ, hwU, hwZ, fun t ht => ?_⟩
  obtain ⟨R₁, R₂, hA, h1, h2⟩ := hs t ht
  obtain ⟨n, Λ, f, P, hP, hlow, hfac⟩ := hc
  obtain ⟨hlg, hlm⟩ := reserves_k1
  have hDc : LC * 0.00000048 * 92 = LC * 92 * 0.00000048 := by ring
  have h1' : ∀ v w, ‖inner ℂ w (R₁ v)‖ ≤ LC * 0.00000048 * 92 * ‖v‖ * ‖w‖ := by
    rw [hDc]; exact h1
  refine ⟨n, B, Λ, f, P, gSemi, mSemi, dRot, hP, fun v => VK.norm_γ_le (rotKappa 1) v, mSemi_le,
    fun v => norm_nonneg _, fun v => norm_nonneg _, rfl, ?_, ?_, hfac⟩
  · exact Centre.lower_of_centre B (A.op t) R₁ R₂ hA Λ gSemi mSemi (fun v => norm_nonneg _)
      (fun v => norm_nonneg _) dRot (θ := 0.023) (by norm_num)
      (Centre.diag_of_bilin R₁ h1') h2 hlg hlm hlow
  · exact Centre.compare_of_split B (A.op t) R₁ R₂ hA gSemi mSemi h1 h2

#print axioms bandCore_of_centre

end Karman.Wake
