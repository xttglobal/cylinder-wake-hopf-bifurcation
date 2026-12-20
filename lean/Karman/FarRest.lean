import Karman.FarOrderDiff
import Karman.FarChart
import Karman.FarCauchy
import Karman.FarBlend

/-!
# The change of the rest of the exterior stream (Cauchy step of the far assembly)

For q = (ξ, θ) off the lines of `rest01_holo`, a bound Mv on e^{−ξ}|D_q rest01C(z)|₂ and Mp on |rest01C(z)(q)| for
|z − λ_c| < .05 gives, for |w − λ_c| ≤ .04, the changes e^{−ξ}|ΔD rest01C|₂ ≤ Mv/.01·|w − λ_c| and
|Δ rest01C| ≤ Mp/.01·|w − λ_c| (`notes/lean/far-assembly-spec.md`, item 4).
-/

noncomputable section
namespace Karman.BaseC
open Real Karman.Wake Karman.Wake.Base Karman.Wake.BaseBound Metric

lemma pn_smul' {s : ℝ} (hs : 0 ≤ s) (a b : ℂ) : pn ((s : ℂ) * a) ((s : ℂ) * b) = s * pn a b := by
  rw [pn_smul, abs_of_nonneg hs]

/-- **Cauchy change of the rest.** -/
theorem rest_change {ξ θ Mv Mp : ℝ}
    (hz : DifferentiableOn ℂ (fun z => rest01C z ξ θ) (ball (center : ℂ) 0.05))
    (hv : ∀ v, DifferentiableOn ℂ (fun z => fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) v)
      (ball (center : ℂ) 0.05))
    (hMv : ∀ z ∈ ball (center : ℂ) 0.05, Real.exp (-ξ) *
      pn (fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) (1, 0))
        (fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ) (0, 1)) ≤ Mv)
    (hMp : ∀ z ∈ ball (center : ℂ) 0.05, ‖rest01C z ξ θ‖ ≤ Mp)
    {w : ℂ} (hw : ‖w - center‖ ≤ 0.04) :
    Real.exp (-ξ) * pn (fderiv ℝ (fun p : ℝ × ℝ => rest01C w p.1 p.2) (ξ, θ) (1, 0) -
          fderiv ℝ (fun p : ℝ × ℝ => rest01C (center : ℂ) p.1 p.2) (ξ, θ) (1, 0))
        (fderiv ℝ (fun p : ℝ × ℝ => rest01C w p.1 p.2) (ξ, θ) (0, 1) -
          fderiv ℝ (fun p : ℝ × ℝ => rest01C (center : ℂ) p.1 p.2) (ξ, θ) (0, 1)) ≤
        Mv / 0.01 * ‖w - center‖ ∧
    ‖rest01C w ξ θ - rest01C (center : ℂ) ξ θ‖ ≤ Mp / 0.01 * ‖w - center‖ := by
  have hd : (0.05 : ℝ) - 0.04 = 0.01 := by norm_num
  have he : (0 : ℝ) ≤ Real.exp (-ξ) := (Real.exp_pos _).le
  set D : ℂ → ℝ × ℝ →L[ℝ] ℂ := fun z => fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) (ξ, θ)
  constructor
  · have h := cauchy_change_pair (c := (center : ℂ)) (d := 0.05) (δ := 0.04) (M := Mv)
      (f := fun z => (Real.exp (-ξ) : ℂ) * D z (1, 0)) (g := fun z => (Real.exp (-ξ) : ℂ) * D z (0, 1))
      (by norm_num) (by norm_num) ((hv (1, 0)).const_mul _) ((hv (0, 1)).const_mul _) ?_ hw
    · rw [hd] at h
      have e : Real.sqrt (‖(Real.exp (-ξ) : ℂ) * D w (1, 0) - (Real.exp (-ξ) : ℂ) * D center (1, 0)‖ ^ 2 +
            ‖(Real.exp (-ξ) : ℂ) * D w (0, 1) - (Real.exp (-ξ) : ℂ) * D center (0, 1)‖ ^ 2) =
          Real.exp (-ξ) * pn (D w (1, 0) - D center (1, 0)) (D w (0, 1) - D center (0, 1)) := by
        rw [← mul_sub, ← mul_sub]
        exact pn_smul' he _ _
      exact e ▸ h
    · intro z hz'
      exact le_of_eq_of_le (pn_smul' he (D z (1, 0)) (D z (0, 1))) (hMv z hz')
  · have h := cauchy_change (c := (center : ℂ)) (d := 0.05) (δ := 0.04) (M := Mp)
      (f := fun z => rest01C z ξ θ) (by norm_num) (by norm_num) hz hMp hw
    rwa [hd] at h

end Karman.BaseC

#print axioms Karman.BaseC.rest_change
