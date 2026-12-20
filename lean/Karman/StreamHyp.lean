import Mathlib

/-! # The interface between the stream in log-polar coordinates and the velocity field

A trial stream of the karman programs is a function `Ψ (ξ + iθ)` of the log-polar variable
`w = ξ + iθ = log z`, `z = x₁ + i x₂` (`notes/lean/trial-stream-spec.md` §§4–5,
`notes/lean/trial-layer-spec.md`). `StreamHyp Ψ c₀ ξL` collects exactly what the passage to a
Lipschitz solenoidal velocity field uses:

* `Ψ` is ℝ-differentiable on ℂ with Lipschitz, bounded derivative;
* `Ψ` is `2πi`-periodic (the stream is single valued in the plane);
* `Ψ = c₀` on `Re w ≤ 0` (the closed unit disc: constant wall value, zero wall velocity);
* `Ψ = 0` on `Re w ≥ ξL` (compact support of the velocity).

The tensor layer (`TrialStream.lean`) proves `StreamHyp` for the stored trials; the lift
(`CurlLift.lean`) turns any `StreamHyp` stream into an element of `TestSol κ`.
-/

namespace Karman.Wake

/-- What the velocity construction needs of a log-polar stream. -/
structure StreamHyp (Ψ : ℂ → ℂ) (c₀ : ℂ) (ξL : ℝ) : Prop where
  diff : Differentiable ℝ Ψ
  lip : ∃ K : NNReal, LipschitzWith K (fderiv ℝ Ψ)
  bound : ∃ M : ℝ, ∀ w, ‖fderiv ℝ Ψ w‖ ≤ M
  periodic : ∀ w, Ψ (w + 2 * Real.pi * Complex.I) = Ψ w
  wall : ∀ w : ℂ, w.re ≤ 0 → Ψ w = c₀
  far : ∀ w : ℂ, ξL ≤ w.re → Ψ w = 0

/-- Control: the constant-zero stream satisfies the interface (it is not contradictory). -/
theorem streamHyp_zero (ξL : ℝ) : StreamHyp (fun _ => (0 : ℂ)) 0 ξL where
  diff := differentiable_const _
  lip := ⟨0, by simpa using LipschitzWith.const (0 : ℂ →L[ℝ] ℂ)⟩
  bound := ⟨0, fun w => by simp⟩
  periodic := fun _ => rfl
  wall := fun _ _ => rfl
  far := fun _ _ => rfl

end Karman.Wake
