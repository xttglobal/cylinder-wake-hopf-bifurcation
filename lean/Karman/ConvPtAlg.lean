import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The algebraic core of the pointwise convection identities (P) and (P†)

All quantities are complex numbers. `x = (X1, X2)`, `N = X1² + X2²`, `R = |x|`, `σ = ±1`; the base stream Ψ has
gradient `(A0, A1)` and Hessian `H` at `x`, the planar trial stream has gradient `(a0, a1)` and Hessian `K`;
`β = (A1, −A0)` is the base velocity and `v = c (a1, −a0)` the trial velocity, `Bki = ∂ᵢβ_k`, `Wki = ∂ᵢv_k`.
The flat fields at the reflected point are `f2 … f6` and the trial data `dx, dt, lap`.
`alg_core`: the flat convection triples represent
`λ_c [(β·∇)v + (v·∇)β − ∇(β·v)]` (direct) and, with `φ = λ_c (β₀v₁ − β₁v₀)` in the curl slot,
`λ_c [−(β·∇)v − (∇v)ᵀβ + ∇(β·v)] − ∇^⊥φ` (adjoint). The symbolic check with the same conventions is
`notes/lean/convpt_pointwise_check.py`.
-/

namespace Karman.Wake.ConvPt

theorem alg_core (X1 X2 R σ A0 A1 H00 H01 H11 a0 a1 K00 K01 K11 c LC sk : ℂ)
    (f2 f3 f4 f5 f6 dx dt lap β0 β1 v0 v1 B00 B01 B10 B11 W00 W01 W10 W11 : ℂ)
    (hN : X1 ^ 2 + X2 ^ 2 ≠ 0) (hR : R ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hsk : sk ≠ 0)
    (hf2 : f2 = (X1 ^ 2 + X2 ^ 2)⁻¹ * (σ * (X1 * A0 + X2 * A1)))
    (hf3 : f3 = (X1 ^ 2 + X2 ^ 2)⁻¹ * (-X2 * A0 + X1 * A1))
    (hf4 : f4 = (X1 ^ 2 + X2 ^ 2)⁻¹ * (σ * ((X1 * X1 * H00 + X1 * X2 * H01 + X2 * X1 * H01 + X2 * X2 * H11) +
      (X2 * X2 * H00 + -X2 * X1 * H01 + X1 * -X2 * H01 + X1 * X1 * H11))))
    (hf5 : f5 = R / (X1 ^ 2 + X2 ^ 2) * (σ * (X1 * A0 + X2 * A1)))
    (hf6 : f6 = R / (X1 ^ 2 + X2 ^ 2) * (-X2 * A0 + X1 * A1))
    (hdx : dx = X1 * a0 + X2 * a1) (hdt : dt = σ * (-X2 * a0 + X1 * a1))
    (hlap : lap = (X1 * X1 * K00 + X1 * X2 * K01 + X2 * X1 * K01 + X2 * X2 * K11) +
      (X2 * X2 * K00 + -X2 * X1 * K01 + X1 * -X2 * K01 + X1 * X1 * K11))
    (hβ0 : β0 = A1) (hβ1 : β1 = -A0) (hv0 : v0 = c * a1) (hv1 : v1 = c * -a0)
    (hB00 : B00 = H01) (hB01 : B01 = H11) (hB10 : B10 = -H00) (hB11 : B11 = -H01)
    (hW00 : W00 = c * K01) (hW01 : W01 = c * K11) (hW10 : W10 = c * -K00) (hW11 : W11 = c * -K01) :
    -- direct, component 0 and 1
    (sk * (c * (-(-X2 / (X1 ^ 2 + X2 ^ 2)) * (LC / sk * (f3 * lap + f4 * dt)) +
        X1 / (X1 ^ 2 + X2 ^ 2) * (σ * (-(LC / sk) * (f2 * lap + f4 * dx))))) =
      LC * (((β0 * W00 + v0 * B00 + (v0 * B00 + β0 * W00)) +
          (β1 * W01 + v0 * B11 + (v1 * B01 + β0 * W11))) -
        ((β0 * W00 + v0 * B00) + (β1 * W10 + v1 * B10)))) ∧
    (sk * (-c * (X1 / (X1 ^ 2 + X2 ^ 2) * (LC / sk * (f3 * lap + f4 * dt)) +
        -X2 / (X1 ^ 2 + X2 ^ 2) * (σ * (-(LC / sk) * (f2 * lap + f4 * dx))))) =
      LC * (((β0 * W10 + v1 * B00 + (v0 * B10 + β1 * W00)) +
          (β1 * W11 + v1 * B11 + (v1 * B11 + β1 * W11))) -
        ((β0 * W01 + v0 * B01) + (β1 * W11 + v1 * B11)))) ∧
    -- adjoint: curl slot, components 0 and 1
    (-c * R⁻¹ * (LC * (f6 * dx - f5 * dt)) = LC * (β0 * v1 - β1 * v0)) ∧
    (sk * (c * (-(-X2 / (X1 ^ 2 + X2 ^ 2)) * (-(LC / sk) * f4 * dt) +
        X1 / (X1 ^ 2 + X2 ^ 2) * (σ * (LC / sk * f4 * dx)))) =
      -(LC * (β0 * W11 + v1 * B01 - (β1 * W01 + v0 * B11))) +
        LC * ((β0 * W00 + v0 * B00) + (β1 * W10 + v1 * B10)) -
        LC * (β0 * (W00 + W00) + β1 * (W01 + W10))) ∧
    (sk * (-c * (X1 / (X1 ^ 2 + X2 ^ 2) * (-(LC / sk) * f4 * dt) +
        -X2 / (X1 ^ 2 + X2 ^ 2) * (σ * (LC / sk * f4 * dx)))) =
      LC * (β0 * W10 + v1 * B00 - (β1 * W00 + v0 * B10)) +
        LC * ((β0 * W01 + v0 * B01) + (β1 * W11 + v1 * B11)) -
        LC * (β0 * (W10 + W01) + β1 * (W11 + W11))) := by
  subst hf2 hf3 hf4 hf5 hf6 hdx hdt hlap hβ0 hβ1 hv0 hv1 hB00 hB01 hB10 hB11 hW00 hW01 hW10 hW11
  rcases hσ with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

end Karman.Wake.ConvPt

#print axioms Karman.Wake.ConvPt.alg_core
