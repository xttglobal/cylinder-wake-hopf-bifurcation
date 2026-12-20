import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The one-dimensional Hardy inequality with weight (1 + s)⁻²

For f ∈ C¹[0, S] with f(0) = 0: ∫₀^S f²/(1 + s)² ≤ 4∫₀^S f′². In s = log r this is the exterior Hardy inequality
‖v/(r(1 + log r))‖_{2,{1<r<R}} ≤ 2‖∂_r v‖_{2,{1<r<R}} for v vanishing on r = 1, the form behind the factor 2 in
paper line 672 (2‖r(1 + log r)f‖_{2,D} ≤ ρ_w) and the ½ in D_R (line 899); `notes/lean/steady-sources.md`, item 2.

Proof: with g = −f²/(1 + s), g′ = f²/(1 + s)² − 2ff′/(1 + s) and ∫g′ = −f(S)²/(1 + S) ≤ 0, so
A := ∫f²/(1 + s)² ≤ ∫2ff′/(1 + s) ≤ A/2 + 2∫f′² by 2ab ≤ a²/2 + 2b².
-/

namespace Karman.Wake
open intervalIntegral Set

theorem hardy_one_dim {f f' : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (h0 : f 0 = 0) :
    ∫ s in (0 : ℝ)..S, f s ^ 2 / (1 + s) ^ 2 ≤ 4 * ∫ s in (0 : ℝ)..S, f' s ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  -- the antiderivative g = −f²/(1 + s) on [0, S]
  have hg : ∀ s ∈ uIcc (0 : ℝ) S, HasDerivAt (fun s => -(f s ^ 2) / (1 + s))
      (f s ^ 2 / (1 + s) ^ 2 - 2 * f s * f' s / (1 + s)) s := by
    intro s hs
    have hs0 : 0 ≤ s := by rw [uIcc_of_le hS] at hs; exact hs.1
    have hne : (1 + s) ≠ 0 := by linarith
    have hp : HasDerivAt (fun s => f s ^ 2) (2 * f s * f' s) s := by
      have h := (hf s).mul (hf s)
      have e : (f * f) = fun y => f y ^ 2 := by funext y; simp [pow_two]
      rw [e] at h
      exact h.congr_deriv (by ring)
    have h1 : HasDerivAt (fun s => -(f s ^ 2)) (-(2 * f s * f' s)) s := hp.neg
    have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := (hasDerivAt_id s).const_add 1
    exact (h1.div h2 hne).congr_deriv (by field_simp; ring)
  have hcont : ContinuousOn (fun s => f s ^ 2 / (1 + s) ^ 2 - 2 * f s * f' s / (1 + s)) (uIcc (0 : ℝ) S) := by
    intro s hs
    have hs0 : 0 ≤ s := by rw [uIcc_of_le hS] at hs; exact hs.1
    have hne : (1 + s) ≠ 0 := by linarith
    have hne2 : (1 + s) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.sub ?_ ?_
    · exact ((hfc.continuousAt.pow 2).div ((continuousAt_const.add continuousAt_id).pow 2) hne2)
    · exact (((continuousAt_const.mul hfc.continuousAt).mul hf'.continuousAt).div
        (continuousAt_const.add continuousAt_id) hne)
  have hFTC := integral_eq_sub_of_hasDerivAt hg (hcont.intervalIntegrable)
  have hend : -(f S ^ 2) / (1 + S) - -(f 0 ^ 2) / (1 + 0) ≤ 0 := by
    have h1 : (0 : ℝ) ≤ f S ^ 2 / (1 + S) := div_nonneg (sq_nonneg _) (by linarith)
    have h2 : -(f 0 ^ 2) / (1 + 0) = 0 := by rw [h0]; norm_num
    rw [h2, neg_div]; linarith
  -- integrability of the pieces
  have iA : IntervalIntegrable (fun s => f s ^ 2 / (1 + s) ^ 2) MeasureTheory.volume 0 S := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have hs0 : 0 ≤ s := by rw [uIcc_of_le hS] at hs; exact hs.1
    exact ((hfc.continuousAt.pow 2).div ((continuousAt_const.add continuousAt_id).pow 2)
      (pow_ne_zero 2 (by linarith : (0:ℝ) < 1 + s).ne')).continuousWithinAt
  have iC : IntervalIntegrable (fun s => 2 * f s * f' s / (1 + s)) MeasureTheory.volume 0 S := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have hs0 : 0 ≤ s := by rw [uIcc_of_le hS] at hs; exact hs.1
    exact (((continuousAt_const.mul hfc.continuousAt).mul hf'.continuousAt).div
        (continuousAt_const.add continuousAt_id) (by linarith : (0:ℝ) < 1 + s).ne').continuousWithinAt
  have iB : IntervalIntegrable (fun s => f' s ^ 2) MeasureTheory.volume 0 S :=
    (hf'.pow 2).intervalIntegrable _ _
  -- A − C ≤ 0
  have hAC : (∫ s in (0 : ℝ)..S, f s ^ 2 / (1 + s) ^ 2) ≤ ∫ s in (0 : ℝ)..S, 2 * f s * f' s / (1 + s) := by
    rw [integral_sub iA iC] at hFTC
    linarith [hFTC, hend]
  -- 2ff'/(1+s) ≤ f²/(2(1+s)²) + 2f'²
  have hpt : ∀ s ∈ Icc (0 : ℝ) S, 2 * f s * f' s / (1 + s) ≤
      (1 / 2) * (f s ^ 2 / (1 + s) ^ 2) + 2 * f' s ^ 2 := by
    intro s hs
    have hpos : 0 < 1 + s := by linarith [hs.1]
    have key : 2 * f s * f' s / (1 + s) = 2 * (f s / (1 + s)) * f' s := by field_simp
    have key2 : f s ^ 2 / (1 + s) ^ 2 = (f s / (1 + s)) ^ 2 := by rw [div_pow]
    rw [key, key2]
    nlinarith [sq_nonneg (f s / (1 + s) / 2 - f' s)]
  have hmono : (∫ s in (0 : ℝ)..S, 2 * f s * f' s / (1 + s)) ≤
      ∫ s in (0 : ℝ)..S, ((1 / 2) * (f s ^ 2 / (1 + s) ^ 2) + 2 * f' s ^ 2) :=
    integral_mono_on hS iC ((iA.const_mul _).add (iB.const_mul _)) hpt
  rw [integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul, integral_const_mul] at hmono
  linarith

/-- **Radial form.** For f ∈ C¹ near [1, R] with f(1) = 0:
∫₁^R f²/(r(1 + log r)²) dr ≤ 4∫₁^R r f′² dr. Same proof with g = −f²/(1 + log r) and 2ab ≤ a²/2 + 2b² for
a = f/(√r(1 + log r)), b = √r f′. -/
theorem hardy_radial {f f' : ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R) (hf : ∀ r ∈ Set.Icc 1 R, HasDerivAt f (f' r) r)
    (hf' : ContinuousOn f' (Set.Icc 1 R)) (h1 : f 1 = 0) :
    ∫ r in (1 : ℝ)..R, f r ^ 2 / (r * (1 + Real.log r) ^ 2) ≤ 4 * ∫ r in (1 : ℝ)..R, r * f' r ^ 2 := by
  have hI : Set.uIcc (1 : ℝ) R = Set.Icc 1 R := Set.uIcc_of_le hR
  have hpos : ∀ r ∈ Set.Icc (1 : ℝ) R, 0 < r := fun r hr => by linarith [hr.1]
  have hlog : ∀ r ∈ Set.Icc (1 : ℝ) R, 0 < 1 + Real.log r := fun r hr => by
    have := Real.log_nonneg hr.1; linarith
  have hfc : ContinuousOn f (Set.Icc 1 R) := fun r hr => (hf r hr).continuousAt.continuousWithinAt
  have hlogc : ContinuousOn (fun r => 1 + Real.log r) (Set.Icc 1 R) := fun r hr =>
    (continuousAt_const.add (Real.continuousAt_log (hpos r hr).ne')).continuousWithinAt
  have hg : ∀ r ∈ Set.uIcc (1 : ℝ) R, HasDerivAt (fun r => -(f r ^ 2) / (1 + Real.log r))
      (f r ^ 2 / (r * (1 + Real.log r) ^ 2) - 2 * f r * f' r / (1 + Real.log r)) r := by
    intro r hr
    rw [hI] at hr
    have hp : HasDerivAt (fun s => f s ^ 2) (2 * f r * f' r) r := by
      have h := (hf r hr).mul (hf r hr)
      have e : (f * f) = fun y => f y ^ 2 := by funext y; simp [pow_two]
      rw [e] at h
      exact h.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 1 + Real.log s) (r⁻¹) r :=
      (Real.hasDerivAt_log (hpos r hr).ne').const_add 1
    have hne := (hlog r hr).ne'
    have hr0 := (hpos r hr).ne'
    have hn : HasDerivAt (fun s => -(f s ^ 2)) (-(2 * f r * f' r)) r := hp.neg
    exact (hn.div h2 hne).congr_deriv (by field_simp; ring)
  have hcA : ContinuousOn (fun r => f r ^ 2 / (r * (1 + Real.log r) ^ 2)) (Set.Icc 1 R) :=
    (hfc.pow 2).div (continuousOn_id.mul (hlogc.pow 2)) fun r hr =>
      (mul_pos (hpos r hr) (pow_pos (hlog r hr) 2)).ne'
  have hcC : ContinuousOn (fun r => 2 * f r * f' r / (1 + Real.log r)) (Set.Icc 1 R) :=
    ((continuousOn_const.mul hfc).mul hf').div hlogc fun r hr => (hlog r hr).ne'
  have hcB : ContinuousOn (fun r => r * f' r ^ 2) (Set.Icc 1 R) := continuousOn_id.mul (hf'.pow 2)
  have iA : IntervalIntegrable (fun r => f r ^ 2 / (r * (1 + Real.log r) ^ 2)) MeasureTheory.volume 1 R :=
    ContinuousOn.intervalIntegrable (hI ▸ hcA)
  have iC : IntervalIntegrable (fun r => 2 * f r * f' r / (1 + Real.log r)) MeasureTheory.volume 1 R :=
    ContinuousOn.intervalIntegrable (hI ▸ hcC)
  have iB : IntervalIntegrable (fun r => r * f' r ^ 2) MeasureTheory.volume 1 R :=
    ContinuousOn.intervalIntegrable (hI ▸ hcB)
  have hFTC := integral_eq_sub_of_hasDerivAt hg (iA.sub iC)
  have hend : -(f R ^ 2) / (1 + Real.log R) - -(f 1 ^ 2) / (1 + Real.log 1) ≤ 0 := by
    have h1' : (0 : ℝ) ≤ f R ^ 2 / (1 + Real.log R) :=
      div_nonneg (sq_nonneg _) (hlog R ⟨hR, le_rfl⟩).le
    have h2 : -(f 1 ^ 2) / (1 + Real.log 1) = 0 := by rw [h1]; norm_num
    rw [h2, neg_div]; linarith
  have hAC : (∫ r in (1 : ℝ)..R, f r ^ 2 / (r * (1 + Real.log r) ^ 2)) ≤
      ∫ r in (1 : ℝ)..R, 2 * f r * f' r / (1 + Real.log r) := by
    rw [integral_sub iA iC] at hFTC
    linarith [hFTC, hend]
  have hpt : ∀ r ∈ Set.Icc (1 : ℝ) R, 2 * f r * f' r / (1 + Real.log r) ≤
      (1 / 2) * (f r ^ 2 / (r * (1 + Real.log r) ^ 2)) + 2 * (r * f' r ^ 2) := by
    intro r hr
    have hr0 := hpos r hr
    have hl := hlog r hr
    set a := f r / (Real.sqrt r * (1 + Real.log r))
    set b := Real.sqrt r * f' r
    have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
    have hsq : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
    have e1 : 2 * f r * f' r / (1 + Real.log r) = 2 * a * b := by
      simp only [a, b]; field_simp
    have e2 : f r ^ 2 / (r * (1 + Real.log r) ^ 2) = a ^ 2 := by
      simp only [a]; rw [div_pow, mul_pow, hs]
    have e3 : r * f' r ^ 2 = b ^ 2 := by simp only [b]; rw [mul_pow, hs]
    rw [e1, e2, e3]
    nlinarith [sq_nonneg (a / 2 - b)]
  have hmono : (∫ r in (1 : ℝ)..R, 2 * f r * f' r / (1 + Real.log r)) ≤
      ∫ r in (1 : ℝ)..R, ((1 / 2) * (f r ^ 2 / (r * (1 + Real.log r) ^ 2)) + 2 * (r * f' r ^ 2)) :=
    integral_mono_on hR iC ((iA.const_mul _).add (iB.const_mul _)) hpt
  rw [integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul, integral_const_mul] at hmono
  linarith

end Karman.Wake

#print axioms Karman.Wake.hardy_one_dim
#print axioms Karman.Wake.hardy_radial
