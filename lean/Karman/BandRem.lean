import Karman.StressColumns
import Karman.StressRep
import Karman.TrialFields
import Karman.JetRest
import Karman.JetStress
import Karman.NestedChecks
import Karman.JetChain
import Karman.JetColumns

/-!
# The stress clauses of `bandData` from the `remainders` decomposition

The three stress clauses of `bandData` (`Main.lean:201–205`: the residual of the trial polynomial against the
stress jet, its adjoint, and their cross pairing, bounded by `chainDReal … chainFFrozen`) and the group `remainders`
(`Main.lean:252–275`) are the same mathematics: `remainders` splits the residual as
`a + b + c + (reciprocal remainder)·K U` (steady correction inside r < 1600, steady correction outside, base change
beyond affine, and the exact reciprocal remainder), and the program's rows (`chain.py:61–66`, frozen rows, radius 0
and .014) are the sums of the same four pieces with the inner constants `A = λ_c·1e-7 ≥ λ_c·G`, `O = λ_c·2e-6 = outer`,
`J ≥ nonlinear S` and `R = 5.1e-9 ≥ tail S`.

Here the stress clauses are proved from one premise `RemOpen`: `remainders` on the open set
`λ ∈ (23.4607, 23.4672)`, `|z − λ| < .0141` (which contains `J × closedBall .014`, so that the `∀ᶠ` and `𝓝ˢ` clauses
of `bandData` are covered). Main's `remainders` is its restriction. The program divides the adjoint row by
`K = chainK` (`chain.py:52`, the lower end of the enclosure of √κ, `.186 < K ≤ .1869`), the pieces are divided by
.186; `rem_row_adjoint` pays the difference from the slack of the `A` term. So two (c) premises become one.

Why `RemOpen` is true of the intended data where `remainders` is: the bound on `a` uses the inner error G of the
steady branch on I = [23.44, 23.49] ⊃ (23.4607, 23.4672); `b` the outer sup on I; `c` the Cauchy estimate of the
base change on |z − λ_c| ≤ .04, and here |z − λ_c| < .0184 (Main's own statement already allows any S ≤ .6251,
i.e. |z − λ_c| ≤ .025).
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set
open scoped Topology InnerProduct
open JetData

/-! ## Scalar facts -/

theorem H0_pos' : (0 : ℝ) < H0 := by
  rw [H0, Rat.cast_pos]; decide +kernel

theorem nonlinear_frozen : 1.005 * nonlinear 0.46 ≤ 0.000025 := by
  norm_num [nonlinear, H0]

theorem nonlinear_real : 1.005 * nonlinear 0.11 ≤ 0.000010 := by
  norm_num [nonlinear, H0]

/-- `K ≤ √κ < .1869` (`chainK_le`). -/
theorem chainK_le' : chainK ≤ 0.1869 := by
  refine chainK_le.trans ?_
  unfold massScale
  rw [show (0.1869 : ℝ) = Real.sqrt (0.1869 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num [rotKappa])

theorem weight_one_ge : 1 ≤ weight 1 := by
  rw [weight_eq_1]; norm_num [up]

theorem tail_frozen : tail 0.46 ≤ 5.1e-9 := by
  norm_num [tail, H0, LC]

theorem tail_real : tail 0.11 ≤ 5.1e-9 := by
  norm_num [tail, H0, LC]

theorem outer_eq : outer = LC * 2e-6 := by
  norm_num [outer]

/-! ## The three row bounds from a decomposition (any inner product space) -/

section Generic
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The direct row: `perturb[0]` of `chain.py:72` bounds the decomposed residual. -/
theorem rem_row_direct (J S G : ℝ) (h : ℂ) (hh : ‖h‖ ≤ S * H0) (hS : S ≤ 0.6251)
    (hG : G ≤ 1e-7) (hN : nonlinear S ≤ J) (hT : tail S ≤ 5.1e-9)
    (K : E →L[ℂ] E) (hk : ∀ x, ‖K x‖ ≤ ‖x‖) (x R a b c : E)
    (he : R = a + b + c +
      ((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x)
    (ha : ‖a‖ ≤ LC * G * weight 0) (hb : ‖b‖ ≤ outer * weight 6) (hc : ‖c‖ ≤ nonlinear S * weight 4)
    (hx : ‖x‖ ≤ chainV 0) :
    ‖R‖ ≤ chainPerturbU (chainFrozenU J) := by
  have hr := jet_rest h S hh hS K hk x R a b c _ _ _ he ha hb hc
  have htail : 0 ≤ tail S :=
    (norm_nonneg _).trans (pencil_tail h S hh (hS.trans (by norm_num)))
  have w0 := weight_nonneg (i := 0) (by norm_num)
  have w4 := weight_nonneg (i := 4) (by norm_num)
  have w6 := weight_nonneg (i := 6) (by norm_num)
  have hv : 0 ≤ chainV 0 := (norm_nonneg _).trans hx
  have h1 : LC * G * weight 0 ≤ LC * 1e-7 * weight 0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG LC_pos.le) w0
  have h2 : outer * weight 6 = LC * 2e-6 * weight 6 := by rw [outer_eq]
  have h3 : nonlinear S * weight 4 ≤ J * weight 4 := mul_le_mul_of_nonneg_right hN w4
  have h4 : tail S * ‖x‖ ≤ 5.1e-9 * chainV 0 :=
    mul_le_mul hT hx (norm_nonneg _) (by norm_num)
  have hX : ‖R‖ ≤ chainFrozenU J + 5.1e-9 * chainV 0 := by unfold chainFrozenU; linarith
  unfold chainPerturbU
  exact hX.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hX) (by norm_num))

/-- The adjoint row: `perturb[1]` of `chain.py:72`. The pieces are divided by .186 (Main's `remainders`), the
program's row by `K = chainK ∈ (.186, .1869]`; the difference (at most `.0009·λ_c·2e-6·w₇`, with `w₇ < 9e-6`) is
paid from the `A` term (`λ_c·1e-7·w₁` against `λ_c·G·w₁·K/.186`, `G ≤ 1.437e-8`, `w₁ ≥ 1`). -/
theorem rem_row_adjoint (J S G : ℝ) (h : ℂ) (hh : ‖h‖ ≤ S * H0) (hS : S ≤ 0.6251)
    (hG : G ≤ 1.437e-8) (hN : 1.005 * nonlinear S ≤ J) (hT : tail S ≤ 5.1e-9)
    (hK : 0.186 < chainK) (hw7 : weight 7 < 9e-6)
    (K : E →L[ℂ] E) (hk : ∀ x, ‖K x‖ ≤ ‖x‖) (x R a b c : E)
    (he : R = a + b + c +
      ((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x)
    (ha : ‖a‖ ≤ LC * G * weight 1 / 0.186) (hb : ‖b‖ ≤ outer * weight 7 / 0.186)
    (hc : ‖c‖ ≤ nonlinear S * ‖x‖ / 0.186) (hx : ‖x‖ ≤ chainV 1) :
    ‖R‖ ≤ chainPerturbZ (chainFrozenZ J) := by
  have hr := jet_rest_adj h S hh hS K hk x R a b c _ _ _ he ha hb hc
  have hK0 : 0 < chainK := chainK_pos hK
  have hK1 := chainK_le'
  have w1 := weight_one_ge
  have w7 := weight_nonneg (i := 7) (by norm_num)
  have hLC := LC_pos
  have hN0 := nonlinear_nonneg S
  have hv : 0 ≤ chainV 1 := (norm_nonneg _).trans hx
  set N := nonlinear S
  set P := LC * G * weight 1 + outer * weight 7 + N * ‖x‖ with hP
  set Q := LC * 1e-7 * weight 1 + LC * 2e-6 * weight 7 + J * chainV 1 with hQ
  have hG0 : LC * G * weight 1 ≤ LC * 1.437e-8 * weight 1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hLC.le) (zero_le_one.trans w1)
  have f2 : N * ‖x‖ ≤ N * chainV 1 := mul_le_mul_of_nonneg_left hx hN0
  have f3 : 1.005 * N * chainV 1 ≤ J * chainV 1 := mul_le_mul_of_nonneg_right hN hv
  have f4 : LC * weight 7 ≤ LC * 9e-6 := mul_le_mul_of_nonneg_left hw7.le hLC.le
  have f5 : LC * 1 ≤ LC * weight 1 := mul_le_mul_of_nonneg_left w1 hLC.le
  have ho : outer * weight 7 = LC * 2e-6 * weight 7 := by rw [outer_eq]
  have pa : 0 ≤ LC * G * weight 1 := by
    have := mul_nonneg ((norm_nonneg a).trans ha) (by norm_num : (0:ℝ) ≤ 0.186)
    rwa [div_mul_cancel₀ _ (by norm_num : (0.186:ℝ) ≠ 0)] at this
  have pb : 0 ≤ outer * weight 7 := mul_nonneg outer_nonneg w7
  have pc : 0 ≤ N * ‖x‖ := mul_nonneg hN0 (norm_nonneg _)
  have f6 : 0 ≤ N * chainV 1 := mul_nonneg hN0 hv
  have hP0 : 0 ≤ P := by rw [hP]; linarith
  have hPK : P * chainK ≤ Q * 0.186 := by
    have : P * chainK ≤ P * 0.1869 := mul_le_mul_of_nonneg_left hK1 hP0
    refine this.trans ?_
    rw [hP, hQ, ho]
    linarith
  have hdiv : P / 0.186 ≤ Q / chainK := by
    rw [div_le_div_iff₀ (by norm_num) hK0]; exact hPK
  have h4 : tail S * ‖x‖ ≤ 5.1e-9 * chainV 1 :=
    mul_le_mul hT hx (norm_nonneg _) (by norm_num)
  have hz : chainFrozenZ J = Q / chainK := by rw [hQ]; rfl
  have hr' : ‖R‖ ≤ P / 0.186 + tail S * ‖x‖ := hr
  have hX : ‖R‖ ≤ chainFrozenZ J + 5.1e-9 * chainV 1 := by linarith
  unfold chainPerturbZ
  exact hX.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hX) (by norm_num))

/-- The cross row: the third total of `chain.py:74` before its guard. -/
theorem rem_row_cross (J S G : ℝ) (h : ℂ) (hh : ‖h‖ ≤ S * H0) (hS : S ≤ 0.6251)
    (hG : G ≤ 1e-7) (hN : nonlinear S ≤ J) (hT : tail S ≤ 5.1e-9)
    (K : E →L[ℂ] E) (hk : ∀ x, ‖K x‖ ≤ ‖x‖) (x y R a b c : E)
    (he : R = a + b + c +
      ((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x)
    (ha : ‖inner ℂ y a‖ ≤ LC * G * weight 2) (hb : ‖inner ℂ y b‖ ≤ outer * weight 8)
    (hc : ‖inner ℂ y c‖ ≤ nonlinear S * weight 3)
    (hx : ‖x‖ ≤ chainV 0) (hy : ‖y‖ ≤ chainV 1) :
    ‖inner ℂ y R‖ ≤ chainScalar (chainFrozenY J) := by
  have htail : 0 ≤ tail S :=
    (norm_nonneg _).trans (pencil_tail h S hh (hS.trans (by norm_num)))
  have hu := pencil_tail_unit h S hh (hS.trans (by norm_num)) K hk x
  have w2 := weight_nonneg (i := 2) (by norm_num)
  have w3 := weight_nonneg (i := 3) (by norm_num)
  have w8 := weight_nonneg (i := 8) (by norm_num)
  have hv0 : 0 ≤ chainV 0 := (norm_nonneg _).trans hx
  have hd : ‖inner ℂ y (((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x)‖ ≤
      5.1e-9 * chainV 0 * chainV 1 := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖y‖ * ‖((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x‖
        ≤ chainV 1 * (tail S * ‖x‖) := mul_le_mul hy hu (norm_nonneg _) ((norm_nonneg _).trans hy)
      _ ≤ chainV 1 * (5.1e-9 * chainV 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hT hx (norm_nonneg _) (by norm_num))
            ((norm_nonneg _).trans hy)
      _ = 5.1e-9 * chainV 0 * chainV 1 := by ring
  have h1 : LC * G * weight 2 ≤ LC * 1e-7 * weight 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG LC_pos.le) w2
  have h2 : outer * weight 8 = LC * 2e-6 * weight 8 := by rw [outer_eq]
  have h3 : nonlinear S * weight 3 ≤ J * weight 3 := mul_le_mul_of_nonneg_right hN w3
  rw [he, inner_add_right, inner_add_right, inner_add_right]
  have t1 := norm_add_le (inner ℂ y a + inner ℂ y b + inner ℂ y c)
    (inner ℂ y (((LC : ℂ) / ((LC : ℂ) + h) - (1 - h / (LC : ℂ) + (h / (LC : ℂ)) ^ 2)) • K x))
  have t2 := norm_add_le (inner ℂ y a + inner ℂ y b) (inner ℂ y c)
  have t3 := norm_add_le (inner ℂ y a) (inner ℂ y b)
  unfold chainScalar chainFrozenY
  linarith

end Generic

/-! ## The trial polynomials are bounded by the program's `v[k]` -/

private theorem monoC_le_one {s t : ℂ} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) (i : ℕ) : ‖monoC s t i‖ ≤ 1 := by
  rw [monoC, norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hs) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) ht)

theorem trial_sum_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : ℕ → E) (k : ℕ)
    {s t : ℂ} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) (hV : ∀ j ∈ Finset.range 6, ‖V j‖ ≤ vv k j + dv k j) :
    ‖∑ j ∈ Finset.range 6, monoC s t j • V j‖ ≤ chainV k := by
  unfold chainV
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul]
  have hm := monoC_le_one hs ht j
  have h0 : 0 ≤ vv k j + dv k j := (norm_nonneg _).trans (hV j hj)
  unfold chainFull
  calc ‖monoC s t j‖ * ‖V j‖ ≤ 1 * (vv k j + dv k j) :=
        mul_le_mul hm (hV j hj) (norm_nonneg _) zero_le_one
    _ ≤ (vv k j + dv k j) * 1.0000001 := by nlinarith

theorem trialV_le (TA : TrialData.TrialArchive)
    (hJet : JetCertified (trialV TA) (VK.em (rotKappa 1)) (Stress.rT TA)) (k : ℕ) (hk : k ≤ 1) :
    ∀ j ∈ Finset.range 6, ‖trialV TA k j‖ ≤ vv k j + dv k j := fun j hj => by
  rw [← (VK.em (rotKappa 1)).norm_map]; exact hJet.2.1 k hk j hj

/-! ## The premise `RemOpen` -/

/-- `remainders` (`Main.lean:252–275`) for the concrete frozen pencil, on the open set
`λ ∈ (23.4607, 23.4672)`, `|z − λ| < .0141` (Main states it on `J × closedBall .014`). -/
def RemOpen (TA : TrialData.TrialArchive) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁) : Prop :=
  ∀ l ∈ Ioo (23.4607 : ℝ) 23.4672, ∀ z ∈ ball (l:ℂ) 0.0141,
    let A := trialFrozen TA Wf l z
    let s := (z - (LC:ℂ)) / (H0:ℂ)
    ∀ S G : ℝ, ‖s‖ ≤ S → S ≤ 0.6251 →
    (G = 0.00000001437 ∨ (l ∈ Icc 23.463916 23.464021 ∧ G = tightG)) →
    ∀ D ≤ (1:ℝ), ∀ t : ℂ, ‖t‖ ≤ D →
    let L := A.op t
    let U := A.U t
    let Z := A.Z (star t)
    let h := z - (LC:ℂ)
    (∃ (K : VK.E₁ →L[ℂ] VK.E₁) (a b c : VK.E₁), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
      L U - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (Stress.rT TA) 0 i =
        a + b + c + ((LC:ℂ) / ((LC:ℂ) + h) - (1 - h/(LC:ℂ) + (h/(LC:ℂ))^2)) • K U ∧
      ‖a‖ ≤ LC * G * weight 0 ∧ ‖b‖ ≤ outer * weight 6 ∧ ‖c‖ ≤ nonlinear S * weight 4 ∧
      ‖inner ℂ Z a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ Z b‖ ≤ outer * weight 8 ∧
      ‖inner ℂ Z c‖ ≤ nonlinear S * weight 3) ∧
    (∃ (K : VK.E₁ →L[ℂ] VK.E₁) (a b c : VK.E₁), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
      ContinuousLinearMap.adjoint L Z -
        ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (VK.em (rotKappa 1)) (Stress.rT TA) 1 i =
        a + b + c + ((LC:ℂ) / ((LC:ℂ) + star h) - (1 - star h/(LC:ℂ) + (star h/(LC:ℂ))^2)) • K Z ∧
      ‖a‖ ≤ LC * G * weight 1/0.186 ∧ ‖b‖ ≤ outer * weight 7/0.186 ∧
      ‖c‖ ≤ nonlinear S * ‖Z‖/0.186 ∧
      ‖inner ℂ U a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ U b‖ ≤ outer * weight 8 ∧
      ‖inner ℂ U c‖ ≤ nonlinear S * weight 3)

/-- Main's `remainders` for the concrete frozen pencil is `RemOpen` restricted to `J × closedBall .014`. -/
theorem remainders_of_open (TA : TrialData.TrialArchive) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    (hR : RemOpen TA Wf) :
    ∀ l ∈ J, ∀ z ∈ closedBall (l:ℂ) 0.014,
    let A := trialFrozen TA Wf l z
    let s := (z - (LC:ℂ)) / (H0:ℂ)
    ∀ S G : ℝ, ‖s‖ ≤ S → S ≤ 0.6251 →
    (G = 0.00000001437 ∨ (l ∈ Icc 23.463916 23.464021 ∧ G = tightG)) →
    ∀ D ≤ (1:ℝ), ∀ t : ℂ, ‖t‖ ≤ D →
    let L := A.op t
    let U := A.U t
    let Z := A.Z (star t)
    let h := z - (LC:ℂ)
    (∃ (K : VK.E₁ →L[ℂ] VK.E₁) (a b c : VK.E₁), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
      L U - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (Stress.rT TA) 0 i =
        a + b + c + ((LC:ℂ) / ((LC:ℂ) + h) - (1 - h/(LC:ℂ) + (h/(LC:ℂ))^2)) • K U ∧
      ‖a‖ ≤ LC * G * weight 0 ∧ ‖b‖ ≤ outer * weight 6 ∧ ‖c‖ ≤ nonlinear S * weight 4 ∧
      ‖inner ℂ Z a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ Z b‖ ≤ outer * weight 8 ∧
      ‖inner ℂ Z c‖ ≤ nonlinear S * weight 3) ∧
    (∃ (K : VK.E₁ →L[ℂ] VK.E₁) (a b c : VK.E₁), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
      ContinuousLinearMap.adjoint L Z -
        ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (VK.em (rotKappa 1)) (Stress.rT TA) 1 i =
        a + b + c + ((LC:ℂ) / ((LC:ℂ) + star h) - (1 - star h/(LC:ℂ) + (star h/(LC:ℂ))^2)) • K Z ∧
      ‖a‖ ≤ LC * G * weight 1/0.186 ∧ ‖b‖ ≤ outer * weight 7/0.186 ∧
      ‖c‖ ≤ nonlinear S * ‖Z‖/0.186 ∧
      ‖inner ℂ U a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ U b‖ ≤ outer * weight 8 ∧
      ‖inner ℂ U c‖ ≤ nonlinear S * weight 3) := by
  intro l hl z hz
  exact hR l ⟨by linarith [hl.1], by linarith [hl.2]⟩ z (closedBall_subset_ball (by norm_num) hz)

/-! ## The stress clauses at one frozen pencil -/

/-- The three stress clauses of `band` for the frozen pencil at `(l, z)`, from `RemOpen` at that point, with
`S` bounding `|(z − λ_c)/H0|`. -/
theorem stress_of_rem (TA : TrialData.TrialArchive) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    (hJet : JetCertified (trialV TA) (VK.em (rotKappa 1)) (Stress.rT TA))
    (hChain : JetChainCertified) (hR : RemOpen TA Wf) (l : ℝ) (z : ℂ)
    (hl : l ∈ Ioo (23.4607 : ℝ) 23.4672) (hz : z ∈ ball (l:ℂ) 0.0141)
    (J S : ℝ) (hs : ‖(z - (LC:ℂ)) / (H0:ℂ)‖ ≤ S) (hS : S ≤ 0.6251)
    (hN : 1.005 * nonlinear S ≤ J) (hT : tail S ≤ 5.1e-9) (t : ℂ) (ht : t ∈ closedBall (0:ℂ) 1) :
    let A := trialFrozen TA Wf l z
    let s := (z - (LC:ℂ)) / (H0:ℂ)
    ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i •
        stressRep (VK.em (rotKappa 1)) (Stress.rT TA) 0 i‖ ≤ chainPerturbU (chainFrozenU J) ∧
    ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
        ∑ i ∈ Finset.range 13, monoC (star s) (star t) i •
          stressRep (VK.em (rotKappa 1)) (Stress.rT TA) 1 i‖ ≤ chainPerturbZ (chainFrozenZ J) ∧
    ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i •
        stressRep (VK.em (rotKappa 1)) (Stress.rT TA) 0 i)‖ ≤ chainScalar (chainFrozenY J) := by
  intro A s
  have ht' : ‖t‖ ≤ 1 := by simpa using ht
  have hG : (0.00000001437 : ℝ) ≤ 1e-7 := by norm_num
  have hG' : (0.00000001437 : ℝ) ≤ 1.437e-8 := by norm_num
  have hK : 0.186 < chainK := hChain.2.2.2.2.2.2.1
  have hw7 : weight 7 < 9e-6 := hChain.2.1.2.1.2
  have hN1 : nonlinear S ≤ J := by have := nonlinear_nonneg S; linarith
  obtain ⟨⟨K, a, b, c, hk, he, ha, hb, hc, hxa, hxb, hxc⟩, K', a', b', c', hk', he', ha', hb', hc', -, -, -⟩ :=
    hR l hl z hz S 0.00000001437 hs hS (Or.inl rfl) 1 le_rfl t ht'
  have hH := H0_pos'
  have hh : ‖z - (LC:ℂ)‖ ≤ S * H0 := by
    rw [norm_div, Complex.norm_of_nonneg hH.le] at hs
    exact (div_le_iff₀ hH).mp hs
  have hh' : ‖star (z - (LC:ℂ))‖ ≤ S * H0 := (norm_star _).le.trans hh
  have hS1 : ‖s‖ ≤ 1 := hs.trans (hS.trans (by norm_num))
  have hU : ‖A.U t‖ ≤ chainV 0 := trial_sum_le (fun j => trialV TA 0 j) 0 hS1 ht' (trialV_le TA hJet 0 zero_le_one)
  have hZ : ‖A.Z (star t)‖ ≤ chainV 1 :=
    trial_sum_le (fun j => trialV TA 1 j) 1 ((norm_star _).le.trans hS1) ((norm_star _).le.trans ht')
      (trialV_le TA hJet 1 le_rfl)
  exact ⟨rem_row_direct J S _ _ hh hS hG hN1 hT K hk _ _ a b c he ha hb hc hU,
    rem_row_adjoint J S _ _ hh' hS hG' hN hT hK hw7 K' hk' _ _ a' b' c' he' ha' hb' hc' hZ,
    rem_row_cross J S _ _ hh hS hG hN1 hT K hk _ _ _ a b c he hxa hxb hxc hU hZ⟩

/-! ## Where the pencils sit -/

theorem LC_bounds : (23.46499 : ℝ) < LC ∧ LC < 23.46501 := by
  constructor <;> norm_num [LC]

theorem H0_ge : (0.04 : ℝ) ≤ H0 := by norm_num [H0]

/-- Frozen discs: `|(z − λ_c)/H0| ≤ .46` for `λ ∈ J`, `|z − λ| < .0141`. -/
theorem frozen_scale {l : ℝ} (hl : l ∈ J) {z : ℂ} (hz : z ∈ ball (l:ℂ) 0.0141) :
    ‖(z - (LC:ℂ)) / (H0:ℂ)‖ ≤ 0.46 := by
  have hH := H0_pos'
  rw [norm_div, Complex.norm_of_nonneg hH.le, div_le_iff₀ hH]
  have h1 : ‖z - (l:ℂ)‖ < 0.0141 := by rwa [mem_ball, dist_eq_norm] at hz
  have h2 : ‖(l:ℂ) - (LC:ℂ)‖ = |l - LC| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h3 : |l - LC| ≤ 0.00421 := by
    obtain ⟨a, b⟩ := LC_bounds
    rw [abs_le]; constructor <;> linarith [hl.1, hl.2]
  have h4 : ‖z - (LC:ℂ)‖ ≤ ‖z - (l:ℂ)‖ + ‖(l:ℂ) - (LC:ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  nlinarith [H0_ge]

/-- Real pencils near `J`: `|scaled x| ≤ .11` for `x ∈ (23.4607, 23.4672)`. -/
theorem real_scale {x : ℝ} (hx : x ∈ Ioo (23.4607 : ℝ) 23.4672) :
    ‖((x:ℂ) - (LC:ℂ)) / (H0:ℂ)‖ ≤ 0.11 := by
  have hH := H0_pos'
  rw [norm_div, Complex.norm_of_nonneg hH.le, div_le_iff₀ hH, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have h3 : |x - LC| ≤ 0.00431 := by
    obtain ⟨a, b⟩ := LC_bounds
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  nlinarith [H0_ge]

/-! ## `bandData` from its core and `RemOpen` -/

/-- `band` of `bandData` without its three stress clauses. -/
def bandCore {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St] (A : StreamPencil VK.E₁) : Prop :=
  A.U 0 ≠ 0 ∧ A.Z 0 ≠ 0 ∧
  ‖VK.ι (rotKappa 1) (A.U 0)‖ ≤ chainWeightU ∧ ‖VK.ι (rotKappa 1) (A.Z 0)‖ ≤ chainWeightZ ∧
  ∀ t ∈ closedBall (0:ℂ) 1,
    ∃ (n : ℕ) (B : VK.E₁ →L[ℂ] VK.E₁) (Λ : VK.E₁ →L[ℂ] EuclideanSpace ℂ (Fin n))
         (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : VK.E₁ →L[ℂ] St) (g m : VK.E₁ → ℝ) (d : ℂ),
      (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
      (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta 1 : ℂ) * Complex.I ∧
      (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
        ((5404319552844595/18014398509481984:ℝ)-rotGamma 1)*‖w‖^2 ≤
          (d * (inner ℂ w (A.op t w) + z)).re + ‖Λ w‖^2) ∧
      (∀ x y, ‖inner ℂ y ((A.op t - B) x)‖ ≤
        0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
        (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
      (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
         (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → VK.E₁)
         (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
        (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
        (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
          ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
          ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
        (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))

/-- **`bandData` of `cylinder_wake_certified` from `bandCore` and `RemOpen`.** -/
theorem bandData_of_rem (TA : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁)
    (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (hWf : ∀ l : ℝ, Wf l l = W l)
    (hJet : JetCertified (trialV TA) (VK.em (rotKappa 1)) (Stress.rT TA))
    (hChain : JetChainCertified) (hR : RemOpen TA Wf)
    (hCore : (∀ l ∈ J, ∀ᶠ x in 𝓝 l, bandCore (St := St) (trialPencil TA W x)) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014), bandCore (St := St) (trialFrozen TA Wf l z))) :
      let band := fun (A : StreamPencil VK.E₁) (s : ℂ) (d₀ e₀ f₀ : ℝ) =>
        (A.U 0 ≠ 0 ∧ A.Z 0 ≠ 0 ∧
        ‖VK.ι (rotKappa 1) (A.U 0)‖ ≤ chainWeightU ∧ ‖VK.ι (rotKappa 1) (A.Z 0)‖ ≤ chainWeightZ ∧
        ∀ t ∈ closedBall (0:ℂ) 1,
          (∃ (n : ℕ) (B : VK.E₁ →L[ℂ] VK.E₁) (Λ : VK.E₁ →L[ℂ] EuclideanSpace ℂ (Fin n))
               (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : VK.E₁ →L[ℂ] St) (g m : VK.E₁ → ℝ) (d : ℂ),
            (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
            (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta 1 : ℂ) * Complex.I ∧
            (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
              ((5404319552844595/18014398509481984:ℝ)-rotGamma 1)*‖w‖^2 ≤
                (d * (inner ℂ w (A.op t w) + z)).re + ‖Λ w‖^2) ∧
            (∀ x y, ‖inner ℂ y ((A.op t - B) x)‖ ≤
              0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
              (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
            (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
               (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
               (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
               (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → VK.E₁)
               (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
              (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
              (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
                ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
                ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
              (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
                  ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
          ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i‖ ≤ d₀ ∧
          ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 1 i‖ ≤ e₀ ∧
          ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
            ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i)‖ ≤ f₀)
      (∀ l ∈ J, ∀ᶠ x in 𝓝 l, band (trialPencil TA W x) (scaled x) chainDReal chainEReal chainFReal) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014),
        band (trialFrozen TA Wf l z) ((z - (LC:ℂ)) / (H0:ℂ)) chainDFrozen chainEFrozen chainFFrozen) := by
  intro band
  constructor
  · intro l hl
    have hI : Ioo (23.4607 : ℝ) 23.4672 ∈ 𝓝 l := Ioo_mem_nhds (by linarith [hl.1]) (by linarith [hl.2])
    filter_upwards [hCore.1 l hl, hI] with x hx hxI
    have hP : trialPencil TA W x = trialFrozen TA Wf x (x:ℂ) := by
      show VK.realPencil (trialV TA) W x = VK.frozenPencil (trialV TA) Wf x (x:ℂ)
      unfold VK.realPencil VK.frozenPencil
      rw [hWf]
    have hsc : ((scaled x : ℝ) : ℂ) = ((x:ℂ) - (LC:ℂ)) / (H0:ℂ) := by
      simp only [scaled]; push_cast; ring
    have hz : (x:ℂ) ∈ ball (x:ℂ) 0.0141 := mem_ball_self (by norm_num)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx
    refine ⟨h1, h2, h3, h4, fun t ht => ⟨h5 t ht, ?_⟩⟩
    rw [hP, hsc]
    exact stress_of_rem TA Wf hJet hChain hR x x hxI hz 0.000010 0.11 (real_scale hxI) (by norm_num)
      nonlinear_real tail_real t ht
  · intro l hl
    have hl' : l ∈ Ioo (23.4607 : ℝ) 23.4672 := ⟨by linarith [hl.1], by linarith [hl.2]⟩
    have hB : ball (l:ℂ) 0.0141 ∈ 𝓝ˢ (closedBall (l:ℂ) 0.014) :=
      isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (by norm_num))
    filter_upwards [hCore.2 l hl, hB] with z hz hzB
    obtain ⟨h1, h2, h3, h4, h5⟩ := hz
    refine ⟨h1, h2, h3, h4, fun t ht => ⟨h5 t ht, ?_⟩⟩
    exact stress_of_rem TA Wf hJet hChain hR l z hl' hzB 0.000025 0.46 (frozen_scale hl hzB) (by norm_num)
      nonlinear_frozen tail_frozen t ht

#print axioms rem_row_direct
#print axioms rem_row_adjoint
#print axioms rem_row_cross
#print axioms remainders_of_open
#print axioms stress_of_rem
#print axioms bandData_of_rem

end Karman.Wake
