import Karman.PeriodicAgree
import Karman.TestCommute
import Karman.TestRotate
import Karman.TimeShiftMem
import Karman.TimeShiftTest
import Karman.TimeShiftY
import Karman.WaveEqShift

namespace Karman.Wake
open MeasureTheory

/-- Translation of the actual weak equation gives the three covariance
identities separately, by varying the frequency and the sign of the state. -/
theorem phase_covariant {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ℝ → Field ℝ → F →ₗ[ℝ] ℝ)
    (R : ℝ → X →L[ℝ] X) (U : ℝ → F →L[ℝ] F) (w : ℝ)
    (T : ℝ → X →L[ℝ] F) (B : X →L[ℝ] F) (N : X →L[ℝ] X →L[ℝ] F)
    (q : ℝ) (rep : X → Oscillation) (u : ℝ → Jet ℝ)
    (hs : ∀ v, (∀ᵐ t ∂dτ, ∀ φ, Test φ → P t φ v = 0) → v = 0)
    (hp : Function.Periodic P (2*Real.pi))
    (hu : ∀ θ y, ∀ᵐ t ∂dτ, ∀ φ, Test φ → P t φ (U θ y) = P (t+θ) φ y)
    (hshift : ∀ t x, ∀ᵐ y ∂spacetime, oscillatory (rep (R t x)) y = ((rep x).W (y.1+t)).u y.2)
    (hshm : ∀ t x, (rep (R t x)).mean.u =ᵐ[dx] (rep x).mean.u)
    (hX : ∀ x, X₀ q (rep x).mean) (hY : ∀ x, Y (rep x))
    (htests : ∀ p x, binder_type% data in (periodic_agree q (rep x)
      (u p) p w (fun t φ => P t φ (T p x)) (fun t φ => P t φ (B x))
      (fun t φ => P t φ (N x x)))) :
    (∀ θ p y, U θ (T p y) = T p (R θ y)) ∧ (∀ θ y, U θ (B y) = B (R θ y)) ∧
    (∀ θ y, U θ (N y y) = N (R θ y) (R θ y)) := by
  apply test_commute P R U w T B N hs
  intro θ p y
  let f := fun (t : ℝ) (φ : Field ℝ) (ω : ℝ) =>
    let z := perturb (rep y) t
    let r := fun x k => ω * (rep y).dt t x k - lin p (u p) z x k + p * conv z.u z x k
    (∫ x, (r x 0 * φ x 0 + r x 1 * φ x 1) ∂dx)
  have hy := time_shift_y (rep y) (hY y) θ time_shift_mem time_shift_test
  have he := wave_eq_shift (rep (R θ y)) (timeShift (rep y) θ) (hY _) hy (hshift θ y)
  have evals (x : X) := periodic_agree q (rep x) (u p) p w (fun t φ => P t φ (T p x))
    (fun t φ => P t φ (B x)) (fun t φ => P t φ (N x x)) (htests p x) (hX x) (hY x)
  refine test_rotate P R U w T B N hp hu θ p y f ?_
    (evals y (rep y) (hX y) (hY y) rfl Filter.EventuallyEq.rfl)
    (evals (R θ y) (timeShift (rep y) θ) (hX y) hy he (hshm θ y))
  intro t
  dsimp only [f, perturb]
  rw [(hY y).1 t, (hY y).2.1 t]

#print axioms phase_covariant
end Karman.Wake
