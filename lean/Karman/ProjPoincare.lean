import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # The one-dimensional projection Poincaré inequality (statement)

The cell step of the separation argument (`../notes/lean/centre-plan.md`, S1 boundary, step 3;
`../karman` fb00dd7 `notes/rigour/oscillation.md`, "Separation proof", step 2) charges the remainder
v − Pv of the tensor Legendre projection to the derivative of v. In one variable this is

  ∫_{x₀}^{x₀+a} |u − Π_m u|² ≤ (a²/M) ∫_{x₀}^{x₀+a} |u'|²,

Π_m the L²(x₀, x₀+a) projection onto polynomials of degree ≤ m. The best M is
M'(m) = min ∫v'²/∫|v − Π_m v|² on (0, 1), which equals the program's constrained eigenvalue M(m) for m = 0, 1
(π², 4π²) and is smaller for m ≥ 2 (`../notes/lean-paper-errors.md`, 19 Dec 15:45 UTC;
`../examples/projection_poincare.py`).

`IsLegProj m x₀ a u p`: the polynomial `p` (degree ≤ m) is that projection of `u`.
`ProjPoincare m M`: the inequality with constant `M` for every interval and every function Lipschitz on it.
-/

noncomputable section
namespace Karman.Wake.Poinc
open scoped ComplexConjugate

/-- `p` is the L²(x₀, x₀ + a) orthogonal projection of `u` onto the polynomials of degree ≤ m. -/
def IsLegProj (m : ℕ) (x₀ a : ℝ) (u : ℝ → ℂ) (p : Polynomial ℂ) : Prop :=
  p.natDegree ≤ m ∧ ∀ q : Polynomial ℂ, q.natDegree ≤ m →
    ∫ x in x₀..x₀ + a, conj (q.eval (x : ℂ)) * (u x - p.eval (x : ℂ)) = 0

/-- The one-dimensional projection Poincaré inequality with constant `M`, on every interval, for every
function Lipschitz on it (`deriv u` is its derivative almost everywhere). -/
def ProjPoincare (m : ℕ) (M : ℝ) : Prop :=
  ∀ (x₀ a : ℝ) (u : ℝ → ℂ) (p : Polynomial ℂ), 0 < a →
    (∃ K, LipschitzOnWith K u (Set.Icc x₀ (x₀ + a))) → IsLegProj m x₀ a u p →
    ∫ x in x₀..x₀ + a, ‖u x - p.eval (x : ℂ)‖ ^ 2 ≤ a ^ 2 / M * ∫ x in x₀..x₀ + a, ‖deriv u x‖ ^ 2

end Karman.Wake.Poinc
