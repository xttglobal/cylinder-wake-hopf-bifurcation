import Karman.FarOrder01

/-!
# The chart premise for the orders ≥ 2 of the exterior stream (certified computation)

`exteriorC = order01C + rest01C` (`FarOrder01.exteriorC_split`). The order-0/1 part is proved in Lean
(`velocity01_le`, `change01_le`); its literal .008 in `wake.cpp:167` is thereby replaced. The rest is bounded by the
program `wake.cpp` (`../karman` at fb00dd7, `rigour/verified/base/`), read by the lead on 19 Dec 2026
(`notes/lean/far-base-plan.md`, item 2):

* `packet.hpp:168–212` (`Profiles`) builds, per chart v ∈ [(2i+1)/16 − 1/16, (2i+1)/16 + 1/16], i < 72 (0 ≤ v ≤ 9,
  v = bθ/t, b = 12/5, t = e^{−ξ/2}), the v-profiles of the stream (W[0]) and of its v-derivative (W[1]) as polynomials
  in u, |u| ≤ 1, on |z − λ_c| ≤ hdisc = .05000000002 (`base.cpp:7`); the keys are w₀ (0,0), w₁ (1,0), w₂₁ (2,1) and the
  packet terms (j, k), 2 ≤ j ≤ 8, the latter times 1 − rise(7, 9, v).
* `wake.cpp:120–131` skips j < 2 (w₀, w₁ and the harmonic (0,1), (1,0): exactly `order01C`) and sums at R = 179000,
  T = R^{−1/2}, l = log R: wake terms T^j l^k[T²((j/2 + k)m + |v|n/2) + (12/5)Tn] (e^{−ξ}|∂_ξ| + e^{−ξ}|∂_θ| of
  t^jξ^kW(v)), harmonic terms T^j(l + π)^k|pot|·T²(j + 2k); stream sums without the derivative factors. Values at R
  bound every r ≥ R by the monotonicity of t^jξ^k for ξ ≥ log R (`base.md` 497–512). Maxima over the charts:
  du = 7.06853394e-08, dp = 8.04276122e-05, record `repaired/wake.log:10` ("higher velocity 7.06853394e-08 stream
  8.04276122e-05"), job 61e1fe211135. sha256 at fb00dd7: wake.cpp 44b13705…, repaired/wake.log 95ec4065…; packet.hpp and
  base.cpp as pinned in `rigour/SHA256SUMS`. Ledger row S4.

Part (ii) (the harmonic orders j ≥ 2 for every θ) is a consequence of the program's computation rather than its
printed comparison: the harmonic terms of the loop are θ-independent bounds and nonnegative summands of du and dp.
-/

namespace Karman.BaseC
open Real Karman.Wake.Base Metric

open private phase from Karman.BaseExterior

/-- The harmonic orders 2–6 of the exterior stream (the first summand of `rest01C`). -/
noncomputable def harm2C (z : ℂ) (ξ θ : ℝ) : ℂ :=
  let t := Real.exp (-ξ / 2)
  let w : ℂ := (ξ : ℂ) + Complex.I * ((θ - π : ℝ) : ℂ)
  ∑ j ∈ Finset.Ico (2 : ℕ) 7,
    let rot := Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ) / 2)
    (t : ℂ) ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
      potentialC z j m * (((rot * phase j * w ^ m).re : ℝ) : ℂ)

/-- The two flat partials of a ℂ-valued function of (ξ, θ), summed in modulus, times e^{−ξ}. -/
noncomputable def flatVel (F : ℝ × ℝ → ℂ) (ξ θ : ℝ) : ℝ :=
  Real.exp (-ξ) * (‖fderiv ℝ F (ξ, θ) (1, 0)‖ + ‖fderiv ℝ F (ξ, θ) (0, 1)‖)

/-- (b) premise, ledger S4, `wake.cpp` du and dp: for |z − λ_c| ≤ .05, r ≥ 179000 and 0 < θ < π, (i) on the charts
v = (12/5)θe^{ξ/2} ≤ 9 the orders ≥ 2 have flat velocity ≤ du and modulus ≤ dp; (ii) the harmonic orders j ≥ 2 alone
have the same bounds for every θ. Stated wherever the function is differentiable at (ξ, θ). -/
def ChartRestCertified : Prop :=
  ∀ z ∈ closedBall (center : ℂ) 0.05, ∀ ξ θ : ℝ, Real.log 179000 ≤ ξ → 0 < θ → θ < π →
    ((12 / 5 : ℝ) * θ * Real.exp (ξ / 2) ≤ 9 →
      (DifferentiableAt ℝ (fun q : ℝ × ℝ => rest01C z q.1 q.2) (ξ, θ) →
        flatVel (fun q : ℝ × ℝ => rest01C z q.1 q.2) ξ θ ≤ 7.06853394e-08) ∧
      ‖rest01C z ξ θ‖ ≤ 8.04276122e-05) ∧
    ((DifferentiableAt ℝ (fun q : ℝ × ℝ => harm2C z q.1 q.2) (ξ, θ) →
        flatVel (fun q : ℝ × ℝ => harm2C z q.1 q.2) ξ θ ≤ 7.06853394e-08) ∧
      ‖harm2C z ξ θ‖ ≤ 8.04276122e-05)

/-- `rest01C` is the harmonic part plus the cut t²ξw₂₁ term plus the packet. -/
theorem rest01C_eq (z : ℂ) (ξ θ : ℝ) :
    rest01C z ξ θ = harm2C z ξ θ +
      ((1 - rise (π / 4) (π / 2) θ : ℝ) : ℂ) *
        ((Real.exp (-ξ / 2) : ℂ) ^ 2 * (ξ : ℂ) *
          (slopeC z * (sqrtC z * (θ : ℂ) / (2 * (Real.exp (-ξ / 2) : ℂ))) *
            Complex.exp (-((sqrtC z * (θ : ℂ) / (2 * (Real.exp (-ξ / 2) : ℂ))) ^ 2)))) +
      polynomialPacketC z ξ θ (Real.exp (-ξ / 2)) := rfl

end Karman.BaseC

#print axioms Karman.BaseC.rest01C_eq
