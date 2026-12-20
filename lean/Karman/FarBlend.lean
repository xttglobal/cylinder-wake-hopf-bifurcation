import Karman.FarPolar
import Karman.FarCauchy

/-!
# The blend of interior and exterior streams on the join

On bx 167 ≤ ξ ≤ bx 174 the matched stream is p = (1 − χ)I + χE with χ = rise(bx 167, bx 174, ξ). For two parameters
the difference of the flat gradients splits as (1 − χ)ΔDI + χΔDE + χ'(ΔE − ΔI)dξ, so in the Euclidean norm of the
two flat partials

    |ΔDp| ≤ (1 − χ)|ΔDI| + χ|ΔDE| + |χ'|(|ΔE| + |ΔI|),

with |χ'| ≤ 15/(8(hi − lo)) (the maximum of the quintic's slope 30z²(1 − z)² is 15/8). This is the product-rule
step of `wake.cpp:169` (`15*(stream + .276)/(8*w*179000)`), `../karman` at fb00dd7.
-/

namespace Karman.Wake
open Real Filter Set Karman.Wake.Base Karman.BaseC
open scoped Topology

/-- The Euclidean norm (|a|² + |b|²)^{1/2} of a pair of complex numbers. -/
noncomputable def pn (a b : ℂ) : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)

lemma pn_eq (a b : ℂ) : pn a b = ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm ![a, b]‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; rfl

lemma pn_add (a b c d : ℂ) : pn (a + c) (b + d) ≤ pn a b + pn c d := by
  rw [pn_eq, pn_eq, pn_eq]
  have : (EuclideanSpace.equiv (Fin 2) ℂ).symm ![a + c, b + d] =
      (EuclideanSpace.equiv (Fin 2) ℂ).symm ![a, b] + (EuclideanSpace.equiv (Fin 2) ℂ).symm ![c, d] := by
    rw [← map_add]; congr 1; ext i; fin_cases i <;> simp
  rw [this]; exact norm_add_le _ _

lemma pn_smul (s : ℝ) (a b : ℂ) : pn ((s : ℂ) * a) ((s : ℂ) * b) = |s| * pn a b := by
  unfold pn
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_abs]

lemma pn_fst (a : ℂ) : pn a 0 = ‖a‖ := by
  unfold pn; rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]

/-- The quintic's slope is at most 15/8 on [0, 1]. -/
lemma abs_q5'_le_sharp {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : |q5' z| ≤ 15 / 8 := by
  have e : q5' z = 30 * (z * (1 - z)) ^ 2 := by unfold q5'; ring
  have hzz : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
  have hz0 : 0 ≤ z * (1 - z) := mul_nonneg h0 (by linarith)
  rw [e, abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul hzz hzz hz0 (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- Off its break points, |rise'| ≤ 15/(8(hi − lo)). -/
lemma rise_deriv_sharp {lo hi x : ℝ} (hlh : lo < hi) (h1 : x ≠ lo) (h2 : x ≠ hi) :
    HasDerivAt (rise lo hi) (deriv (rise lo hi) x) x ∧ |deriv (rise lo hi) x| ≤ 15 / (8 * (hi - lo)) := by
  obtain ⟨hd, -⟩ := rise_pw lo hi x h1 h2
  refine ⟨hd.hasDerivAt, ?_⟩
  have hpos : 0 < hi - lo := by linarith
  rcases lt_or_gt_of_ne h1 with hl | hl
  · have e : rise lo hi =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds hl] with y hy
      exact rise_low hy.le
    rw [e.deriv_eq, deriv_const, abs_zero]; positivity
  rcases lt_or_gt_of_ne h2 with hh | hh
  · have e : rise lo hi =ᶠ[𝓝 x] fun y => q5 ((y - lo) / (hi - lo)) := by
      filter_upwards [eventually_gt_nhds hl, eventually_lt_nhds hh] with y hy1 hy2
      exact rise_mid hy1 hy2
    have hq := hasDerivAt_q5_affine lo hi x
    rw [e.deriv_eq, hq.deriv, abs_mul, abs_of_pos (by positivity : 0 < 1 / (hi - lo))]
    have := abs_q5'_le_sharp (z := (x - lo) / (hi - lo)) (div_nonneg (by linarith) hpos.le)
      ((div_le_one hpos).2 (by linarith))
    calc |q5' ((x - lo) / (hi - lo))| * (1 / (hi - lo)) ≤ 15 / 8 * (1 / (hi - lo)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 15 / (8 * (hi - lo)) := by field_simp
  · have e : rise lo hi =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds hl, eventually_gt_nhds hh] with y hy1 hy2
      exact rise_high hy1 hy2.le
    rw [e.deriv_eq, deriv_const, abs_zero]; positivity

/-- The derivative of a blend (1 − χ(ξ))I + χ(ξ)E of two ℂ-valued functions of (ξ, θ). -/
lemma hasFDerivAt_blend {I E : ℝ × ℝ → ℂ} {DI DE : ℝ × ℝ →L[ℝ] ℂ} {χ : ℝ → ℝ} {c : ℝ} {q : ℝ × ℝ}
    (hI : HasFDerivAt I DI q) (hE : HasFDerivAt E DE q) (hχ : HasDerivAt χ c q.1) :
    HasFDerivAt (fun p : ℝ × ℝ => ((1 - χ p.1 : ℝ) : ℂ) * I p + ((χ p.1 : ℝ) : ℂ) * E p)
      (((1 - χ q.1 : ℝ) : ℂ) • DI + I q • -((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
        (((χ q.1 : ℝ) : ℂ) • DE + E q • ((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))))) q := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => χ p.1) (c • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hχ.hasFDerivAt.comp q hasFDerivAt_fst).congr_fderiv (by ext <;> simp [mul_comm])
  have hχq : HasFDerivAt (fun p : ℝ × ℝ => ((χ p.1 : ℝ) : ℂ)) ((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) q :=
    (Complex.ofRealCLM.hasFDerivAt.comp q h1).congr_fderiv (by ext <;> simp)
  have hf : (fun p : ℝ × ℝ => ((1 - χ p.1 : ℝ) : ℂ)) = fun p => (1 : ℂ) - ((χ p.1 : ℝ) : ℂ) := by
    funext p; push_cast; ring
  have h1χ : HasFDerivAt (fun p : ℝ × ℝ => ((1 - χ p.1 : ℝ) : ℂ)) (-((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))) q := by
    rw [hf]
    exact ((hasFDerivAt_const (1 : ℂ) q).sub hχq).congr_fderiv (by simp)
  exact (h1χ.mul hI).add (hχq.mul hE)

/-- **The blend bound.** With χ ∈ [0, 1], the Euclidean norm of the flat partials of the difference of two blends
(same χ) is at most (1 − χ)|ΔDI| + χ|ΔDE| + |c|(|ΔE| + |ΔI|). -/
theorem blend_diff_le {I₁ E₁ I₂ E₂ : ℝ × ℝ → ℂ} {DI₁ DE₁ DI₂ DE₂ : ℝ × ℝ →L[ℝ] ℂ} {χ : ℝ → ℝ} {c : ℝ}
    {q : ℝ × ℝ} (h0 : 0 ≤ χ q.1) (h1 : χ q.1 ≤ 1)
    (hI₁ : HasFDerivAt I₁ DI₁ q) (hE₁ : HasFDerivAt E₁ DE₁ q)
    (hI₂ : HasFDerivAt I₂ DI₂ q) (hE₂ : HasFDerivAt E₂ DE₂ q) (hχ : HasDerivAt χ c q.1) :
    pn ((fderiv ℝ (fun p : ℝ × ℝ => ((1 - χ p.1 : ℝ) : ℂ) * I₁ p + ((χ p.1 : ℝ) : ℂ) * E₁ p) q - fderiv ℝ (fun p : ℝ × ℝ => ((1 - χ p.1 : ℝ) : ℂ) * I₂ p + ((χ p.1 : ℝ) : ℂ) * E₂ p) q) (1, 0))
      ((fderiv ℝ (fun p : ℝ × ℝ => ((1 - χ p.1 : ℝ) : ℂ) * I₁ p + ((χ p.1 : ℝ) : ℂ) * E₁ p) q - fderiv ℝ (fun p : ℝ × ℝ => ((1 - χ p.1 : ℝ) : ℂ) * I₂ p + ((χ p.1 : ℝ) : ℂ) * E₂ p) q) (0, 1)) ≤
      (1 - χ q.1) * pn ((DI₁ - DI₂) (1, 0)) ((DI₁ - DI₂) (0, 1)) +
        χ q.1 * pn ((DE₁ - DE₂) (1, 0)) ((DE₁ - DE₂) (0, 1)) +
        |c| * (‖E₁ q - E₂ q‖ + ‖I₁ q - I₂ q‖) := by
  rw [(hasFDerivAt_blend hI₁ hE₁ hχ).fderiv, (hasFDerivAt_blend hI₂ hE₂ hχ).fderiv]
  set s := χ q.1
  -- the two partials of the difference, written as three pairs
  have e10 : ∀ (D₁ D₂ F₁ F₂ : ℝ × ℝ →L[ℝ] ℂ) (a₁ a₂ b₁ b₂ : ℂ),
      ((((1 - s : ℝ) : ℂ) • D₁ + a₁ • -((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
          (((s : ℝ) : ℂ) • F₁ + b₁ • ((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))))) -
        (((1 - s : ℝ) : ℂ) • D₂ + a₂ • -((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
          (((s : ℝ) : ℂ) • F₂ + b₂ • ((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))))) (1, 0) =
        ((1 - s : ℝ) : ℂ) * (D₁ - D₂) (1, 0) + ((s : ℝ) : ℂ) * (F₁ - F₂) (1, 0) +
          (c : ℂ) * ((b₁ - b₂) - (a₁ - a₂)) := by
    intro D₁ D₂ F₁ F₂ a₁ a₂ b₁ b₂
    simp only [sub_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast; ring
  have e01 : ∀ (D₁ D₂ F₁ F₂ : ℝ × ℝ →L[ℝ] ℂ) (a₁ a₂ b₁ b₂ : ℂ),
      ((((1 - s : ℝ) : ℂ) • D₁ + a₁ • -((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
          (((s : ℝ) : ℂ) • F₁ + b₁ • ((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))))) -
        (((1 - s : ℝ) : ℂ) • D₂ + a₂ • -((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
          (((s : ℝ) : ℂ) • F₂ + b₂ • ((c : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))))) (0, 1) =
        ((1 - s : ℝ) : ℂ) * (D₁ - D₂) (0, 1) + ((s : ℝ) : ℂ) * (F₁ - F₂) (0, 1) + 0 := by
    intro D₁ D₂ F₁ F₂ a₁ a₂ b₁ b₂
    simp only [sub_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast; ring
  rw [e10, e01]
  refine (pn_add _ _ _ _).trans ?_
  refine add_le_add ((pn_add _ _ _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))) ?_
  · rw [pn_smul, abs_of_nonneg (by linarith)]
  · rw [pn_smul, abs_of_nonneg h0]
  · rw [pn_fst, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact norm_sub_le _ _

end Karman.Wake

#print axioms Karman.Wake.rise_deriv_sharp
#print axioms Karman.Wake.blend_diff_le
