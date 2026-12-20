import Karman.HTarget
import Karman.PhaseIsom
import Karman.MeanIndex
import Karman.MeanDec
import Karman.MeanKern
import Karman.OscKernel
import Karman.OscRep
import Karman.OscOnto
import Karman.BinderType

/-! Combine the steady inverse and Galdi's oscillatory Fredholm theorem. -/
namespace Karman.Wake
open MeasureTheory

theorem phase_fredholm {X F U D C : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (l w q : ℝ) (u : Jet ℝ) (T : X →L[ℝ] F) (L : D →L[ℝ] C)
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace)
    (data : ∃ (A : X →ₗ[ℝ] U) (B : F →ₗ[ℝ] hTarget) (i : D →ₗ[ℝ] X)
        (j : C →ₗ[ℝ] F) (k : U →ₗ[ℝ] X) (n : hTarget →ₗ[ℝ] F),
      (∀ x, A x = 0 ↔ ∃ d, i d = x) ∧ (∀ f, B f = 0 ↔ ∃ c, j c = f) ∧
      (∀ d, T (i d) = j (L d)) ∧ (∀ d, M (i d) = 0) ∧
      (∀ x, A (k x) = x) ∧ (∀ v, B (n v) = v) ∧
      (∀ x, ‖k x‖ = ‖x‖) ∧ (∀ x, (rep (k x)).mean.u =ᵐ[dx] 0) ∧
      (∀ x, Exterior.Qgraph Ω l w u (rep (k x)) (B (T (k x))).val))
    (periodFredholm : binder_type% periodFredholm in galdi_oscillatory)
    (hq : admissible q) (hl : 0 < l) (hw : 0 < w) (hu : Karman.Wake.X q u)
    (h₁ : H1 q l u) (hL : Function.Surjective L)
    (Pm : F →ₗ[ℝ] Field ℝ)
    (hpr : ∀ x, ∃ p : Pressure ℝ, D1 q p ∧ ∀ᵐ y ∂dx, ∀ i,
      Pm (T x) y i = -lin l u (rep x).mean y i + p.grad y i)
    (hzero : ∀ x, M x = 0 → (rep x).mean.u =ᵐ[dx] 0 → x = 0)
    (hn : ∀ x, ‖x‖ = Xnorm q (rep x).mean + Ynorm (rep x))
    (hx : ∀ x, X₀ q (rep x).mean) (hy : ∀ x, Y (rep x) ∧ waveform (rep x) = M x)
    (hback : ∀ a : Oscillation, X₀ q a.mean → Y a →
      ∃ x, M x = waveform a ∧ (rep x).mean.u =ᵐ[dx] a.mean.u) :
    FiniteDimensional ℝ (F ⧸ LinearMap.range T.toLinearMap) ∧
    Module.finrank ℝ (F ⧸ LinearMap.range T.toLinearMap) =
      Module.finrank ℝ (LinearMap.ker T.toLinearMap) := by
  obtain ⟨A,B,i,j,k,n,hi,hj,hd,hmi,hk,hv,his,hz,hQ⟩ := data
  let Q := B.comp (T.toLinearMap.comp k)
  obtain ⟨hi₀,hBT,hM⟩ := mean_dec T.toLinearMap A B L.toLinearMap i j M.toLinearMap hi hj hd hmi
  have hA := mean_kern A k M.toLinearMap hk hM (fun x h => hzero _ h (hz x))
  obtain ⟨he,heq⟩ := osc_kernel A k M hk hM hA
  obtain ⟨hf,eq⟩ := galdi_oscillatory periodFredholm l w q u hq hl hw hu (M.toLinearMap.comp k)
    hTarget.subtypeₗᵢ (fun x => rep (k x)) Q he (osc_rep q rep M k hn hx hy his hz)
    (osc_onto q rep M A k heq hback) (fun v => v.property) htarget_onto hQ
  have inj := mean_index T A q l u (fun x => (rep x).mean) Pm h₁ hx hpr
    (fun x ha => hzero x (hM x ha))
  exact phase_isom T.toLinearMap Q A B L.toLinearMap hL inj
    ⟨i,j,k,n,hi₀,fun f => (hj f).mp,hd,hk,hv,hBT,fun _ => rfl⟩ hf eq

#print axioms phase_fredholm
end Karman.Wake
