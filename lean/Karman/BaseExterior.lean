import Karman.BaseData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Exterior perturbation stream of C on the upper half-plane

The variables in `karmanhopf/notes/wake.md` are ξ = log r, t = r^(-1/2),
θ in radians, v = b θ/t and y = √λ θ/(2t). The powers of ξ here are
independent of the parameter powers in `BaseData`.
-/

noncomputable section
namespace Karman.Wake.Base
open Real

/-- The increasing quintic transition used for both the blend and the cutoffs. -/
def rise (lo hi x : ℝ) : ℝ :=
  if x ≤ lo then 0 else if hi ≤ x then 1 else
    let z := (x - lo) / (hi - lo)
    10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5

private def erf (y : ℝ) : ℝ := 2 / √π * (∫ s in (0 : ℝ)..y, Real.exp (-(s ^ 2)))
private def erfc (y : ℝ) : ℝ := 1 - erf y
private def b : ℝ := 12 / 5
private def amplitude (l : ℝ) : ℝ := flux l ^ 2 / (4 * π * l * √l)

/-- The three elementary profiles W₀, t W₁ and t² ξ W₂₁. -/
private def elementary (l ξ θ t : ℝ) : ℝ :=
  let y := √l * θ / (2 * t)
  let g := Real.exp (-(y ^ 2))
  let w₀ := -flux l * erfc y / (2 * l)
  let w₁ := amplitude l * (√(π / 2) * erfc (√2 * y) + √π / 2 * g * erf y)
  let w₂₁ := slope l * y * g
  (1 - rise (π / 4) (π / 2) θ) * (w₀ + t * w₁ + t ^ 2 * ξ * w₂₁)

private def phase (j : ℕ) : ℂ := if j % 2 = 0 then Complex.I else 1

/-- Real parts of the harmonic potentials with the cut along θ = 0. -/
private def harmonic (l ξ θ t : ℝ) : ℝ :=
  let z : ℂ := (ξ : ℂ) + Complex.I * ((θ - π : ℝ) : ℂ)
  let h₀ := flux l * (1 - θ / π) / (2 * l)
  let h₁ := -amplitude l * √(π / 2) * Real.cos (θ / 2)
  h₀ + t * h₁ + ∑ j ∈ Finset.Ico (2 : ℕ) 7,
    let rot := Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ) / 2)
    t ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
      potential l j m * (rot * phase j * z ^ m).re

/-- Coefficient of t^j ξ^k in H at θ = 0, by the binomial theorem. -/
private def axis (l : ℝ) (j k : ℕ) : ℝ :=
  if j = 0 then (if k = 0 then flux l / (2 * l) else 0)
  else if j = 1 then (if k = 0 then -amplitude l * √(π / 2) else 0)
  else if j ≤ 6 then
    ∑ m ∈ Finset.Ico k (j / 2 + 1),
      potential l j m * (Nat.choose m k : ℝ) *
        (phase j * (-Complex.I * (π : ℂ)) ^ (m - k)).re
  else 0

/-- Coefficient in H_ξξ at θ = 0, including the derivatives of t^i. -/
private def axisSecond (l : ℝ) (i k : ℕ) : ℝ :=
  (i : ℝ) ^ 2 / 4 * axis l i k -
    (i : ℝ) * (k + 1 : ℝ) * axis l i (k + 1) +
    (k + 1 : ℝ) * (k + 2 : ℝ) * axis l i (k + 2)

-- Orders 7 and 8 start at zero and only receive the axis correction.
private def raw (l : ℝ) (j k : ℕ) (weight : ℕ → ℝ) : ℝ :=
  if j ≤ 6 then ∑ n ∈ Finset.range 95, profileCoeff l j k n * weight n else 0

/-- Correct the value and second v derivative at zero. On the basis
T_n(2v/9-1) these two functionals have weights (-1)^n and
(-1)^n 4 n² (n²-1)/243, respectively. -/
private def adjusted (l v : ℝ) (j k : ℕ) : ℝ :=
  let w := raw l j k fun n => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (2 * v / 9 - 1)
  let w₀ := raw l j k fun n => (-1 : ℝ) ^ n
  let w₂ := raw l j k fun n =>
    (-1 : ℝ) ^ n * 4 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 243
  let c₀ := -axis l j k - w₀
  let c₂ := axisSecond l (j - 2) k / b ^ 2 - w₂
  w + (c₀ * (1 + v ^ 2) + c₂ * v ^ 2 / 2) * Real.exp (-(v ^ 2))

private def polynomialPacket (l ξ θ t : ℝ) : ℝ :=
  let v := b * θ / t
  (1 - rise 7 9 v) * ∑ j ∈ Finset.Ico (2 : ℕ) 9,
    let degree := if j ≤ 6 then j / 2 else (j - 2) / 2
    t ^ j * ∑ k ∈ Finset.range (degree + 1),
      if j = 2 ∧ k = 1 then 0 else ξ ^ k * adjusted l v j k

/-- H + W, with the uniform stream removed. -/
def exterior (l ξ θ : ℝ) : ℝ :=
  let t := Real.exp (-ξ / 2)
  harmonic l ξ θ t + elementary l ξ θ t + polynomialPacket l ξ θ t

end Karman.Wake.Base
