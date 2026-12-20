import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! First variation of the branch equation after division by the signed amplitude. -/

namespace Karman.Wake

open scoped Topology Filter

private theorem even_hasDerivAt_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (he : (fun x => f (-x)) =ᶠ[𝓝 0] f) : HasDerivAt f 0 0 := by
  have h := he.deriv_eq
  rw [deriv_comp_neg, neg_zero, CharZero.neg_eq_self_iff] at h
  simpa only [h] using hf.differentiableAt.hasDerivAt

/-- Evenness kills both parameter derivatives. The explicit amplitude factor
leaves the quadratic forcing evaluated at the leading profile. -/
theorem projected_first {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : E →L[ℝ] E →L[ℝ] F) (T : ℝ → E →L[ℝ] F) (B : E →L[ℝ] F)
    (L W : ℝ → ℝ) (P : ℝ → E) (hL : AnalyticAt ℝ L 0) (hW : AnalyticAt ℝ W 0)
    (ev : ∀ᶠ x in 𝓝 (0 : ℝ), L (-x) = L x ∧ W (-x) = W x)
    (hp : DifferentiableAt ℝ P 0) (hT : DifferentiableAt ℝ T (L 0))
    (eq : ∀ᶠ x in 𝓝 (0 : ℝ), T (L x) (P x) + (W x - W 0) • B (P x) +
      (x * L x) • N (P x) (P x) = 0) :
    T (L 0) (deriv P 0) = -(L 0 • N (P 0) (P 0)) := by
  have dL := even_hasDerivAt_zero hL (ev.mono fun _ h => h.1)
  have dW := even_hasDerivAt_zero hW (ev.mono fun _ h => h.2)
  have dT := (hT.hasDerivAt.scomp 0 dL).clm_apply hp.hasDerivAt
  have dB := B.hasFDerivAt.comp_hasDerivAt 0 hp.hasDerivAt
  have dN := (N.hasFDerivAt.comp_hasDerivAt 0 hp.hasDerivAt).clm_apply hp.hasDerivAt
  have d := (dT.fun_add ((dW.sub_const (W 0)).fun_smul dB)).fun_add
    (((hasDerivAt_id' (0 : ℝ)).fun_mul dL).fun_smul dN)
  apply eq_neg_of_add_eq_zero_left
  simpa using d.unique ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq eq)

#print axioms projected_first

end Karman.Wake
