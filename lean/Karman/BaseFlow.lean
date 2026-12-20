import Karman.BaseExterior
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The common matched base flow C

The spline conventions are those of `karmanhopf/tools/resid.py`, class
`Stored`. We blend the two perturbation streams in log radius and restore
the uniform stream y once. Differentiating the whole stream includes the
term from the derivative of the blend.
-/

noncomputable section
namespace Karman.Wake
namespace Base
open Real

/-- Cox–de Boor basis. A zero denominator at a repeated knot gives zero.
The right endpoint of the clamped radial mesh belongs to the exterior. -/
private def basis (knot : ℕ → ℝ) (x : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if knot i ≤ x ∧ x < knot (i + 1) then 1 else 0
  | d + 1, i =>
    (x - knot i) / (knot (i + d + 1) - knot i) * basis knot x d i +
    (knot (i + d + 2) - x) / (knot (i + d + 2) - knot (i + 1)) *
      basis knot x d (i + 1)

/-- Twelve extra copies of each endpoint. -/
private def radialKnot (j : ℕ) : ℝ := bx (min (j - 12) 174)

/-- Twelve reflected knots at each end of the mesh in units of π/11. -/
private def reflectedKnot (i j : ℕ) : ℝ :=
  let n := spans i
  if j < 12 then -angleKnot i (12 - j)
  else if j ≤ n + 12 then angleKnot i (j - 12)
  else 22 - angleKnot i (2 * n + 12 - j)

/-- Fold the odd reflection into the basis. Out of n+12 basis functions,
the first and last twelve each contribute six signed pairs. -/
private def angularBasis (i j : ℕ) (θ : ℝ) : ℝ :=
  let n := spans i
  let B := basis (reflectedKnot i) (11 * θ / π) 12
  if j < 6 then B j - B (11 - j)
  else if j < n - 6 then B (j + 6)
  else B (j + 6) - B (2 * n + 5 - j)

/-- Upper half-plane spline perturbation. The total explicit wall term is
(e^ξ - (1 + 2ξ)e^(-ξ)) sin θ. Radial indices 0 and 1 have no stream block. -/
def interior (l ξ θ : ℝ) : ℝ :=
  let s := ∑ i ∈ Finset.Ico (2 : ℕ) 186,
    basis radialKnot ξ 12 i * ∑ j ∈ Finset.range (spans i), folded l i j * angularBasis i j θ
  s - (1 + 2 * ξ) * Real.exp (-ξ) * Real.sin θ

/-- The revised seven-strip overlap of `match174c_st`. -/
def matched (l ξ θ : ℝ) : ℝ :=
  let χ := rise (bx 167) (bx 174) ξ
  (1 - χ) * interior l ξ θ + χ * exterior l ξ θ

end Base

/-- Total stream in the wake frame, extended by zero in the solid disc.
The angle of the reflected point is in [0,π], measured from the positive
first axis. The perturbation stream is odd across that axis. -/
def baseStream (l : ℝ) (x : ℝ × ℝ) : ℝ :=
  let r := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
  if r ≤ 1 then 0 else
    let θ := Real.arccos (x.1 / r)
    let p := Base.matched l (Real.log r) θ
    x.2 + (if x.2 < 0 then -p else p)

/-- Wake-frame disturbance w₀ = ∇^⊥ Ψ - e₁. -/
noncomputable def baseFlow (l : ℝ) (x : ℝ × ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then fderiv ℝ (baseStream l) x (0, 1) - 1
  else -fderiv ℝ (baseStream l) x (1, 0)

theorem baseFlow_stream (l : ℝ) (x : ℝ × ℝ) :
    baseFlow l x 0 = fderiv ℝ (baseStream l) x (0,1) - 1 ∧
    baseFlow l x 1 = - fderiv ℝ (baseStream l) x (1,0) :=
  ⟨rfl, rfl⟩

#print axioms baseFlow_stream

end Karman.Wake
