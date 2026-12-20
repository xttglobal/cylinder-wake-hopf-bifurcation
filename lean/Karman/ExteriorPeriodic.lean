import Karman.ExteriorSpaces

/-!
# Galdi's steady and time-periodic problems on an exterior domain

The spatial measure, the spaces of admissible fields and the kinetic energy
depend on the domain. Time and the representatives of the fields are shared
with the unit-disc formulation in `Karman.Statement`.
-/

noncomputable section
namespace Karman.Wake.Exterior

open MeasureTheory Filter
open scoped Topology ContDiff Real

variable (D : Set Point)

def Xnorm (q : ℝ) (v : Jet ℝ) :=
  ((Xcoords q v).map fun a => lpNorm a.2 (.ofReal a.1) (dx D)).sum

/-- Extend the map to Lᵖ representatives by zero outside its domain. -/
def LpRep (p : ℝ) (f : Point → ℝ) : Lp ℝ (.ofReal p) (dx D) := by
  classical
  exact if h : MemLp f (.ofReal p) (dx D) then h.toLp f else 0

def AnalyticLp (p : ℝ) (f : ℝ → Point → ℝ) (l : ℝ) : Prop :=
  ∃ hp : 1 ≤ ENNReal.ofReal p,
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp⟩
    AnalyticAt ℝ (fun t => LpRep D p (f t)) l

def AnalyticFlow (q : ℝ) (b : ℝ → Flow) (l : ℝ) : Prop :=
  (∀ i, AnalyticLp D q (fun t x => (b t).pr.grad x i) l) ∧
  ∀ k : ℕ,
    let c := fun t => (Xcoords q (b t).vel)[k]?.getD (1,0)
    AnalyticLp D (c l).1 (fun t => (c t).2) l

def Steady (q l : ℝ) (s : Flow) : Prop :=
  X D q s.vel ∧ D1 D q s.pr ∧ Solenoidal D s.vel ∧ Trace D s.vel e₁ ∧
  Tendsto s.vel.u (comap radius atTop) (𝓝 0) ∧
  ∀ᵐ x ∂(dx D), ∀ k,
    lap s.vel x k + l * (s.vel.d 0 x k - conv s.vel.u s.vel x k) = s.pr.grad x k

def H1 (q l : ℝ) (u : Jet ℝ) : Prop :=
  ∀ v : Jet ℝ, X₀ D q v → ∀ p : Pressure ℝ, D1 D q p →
    lin l u v =ᵐ[dx D] p.grad → v.u =ᵐ[dx D] 0

def H2 (l w : ℝ) (u : Jet ℝ) : Prop :=
  0 < w ∧ Simple D l u (w * Complex.I) ∧
    ∀ k : ℕ, 2 ≤ k → Resolvent D l u (k * (w * Complex.I))

def spacetime := dτ.prod (dx D)

def Y (a : Oscillation) : Prop :=
  Function.Periodic a.W (2*π) ∧ Function.Periodic a.dt (2*π) ∧
  (∀ᵐ t ∂dτ, Z D (a.W t) ∧ H₂ D (a.W t).u ∧ H₂ D (a.dt t)) ∧
  MemLp (oscillatory a) 2 (spacetime D) ∧ MemLp (joint a.dt) 2 (spacetime D) ∧
  (∀ i, MemLp (joint fun t => (a.W t).d i) 2 (spacetime D)) ∧
  (∀ i j, MemLp (joint fun t => (a.W t).dd i j) 2 (spacetime D)) ∧
  ∀ᵐ x ∂(dx D), (∫ t, (a.W t).u x ∂dτ) = 0 ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ (2*π) →
      (∫ t, deriv φ t • (a.W t).u x ∂dτ) = -(∫ t, φ t • a.dt t x ∂dτ)

def Ynorm (a : Oscillation) :=
  lpNorm (oscillatory a) 2 (spacetime D) + lpNorm (joint a.dt) 2 (spacetime D) +
  ∑ i, (lpNorm (joint fun t => (a.W t).d i) 2 (spacetime D) +
    ∑ j, lpNorm (joint fun t => (a.W t).dd i j) 2 (spacetime D))

def K (a : Oscillation) := (∫ y, sq (oscillatory a y) ∂(spacetime D)) / (4*π)

/-- Test the periodic perturbation equation against compact solenoidal fields in D. -/
def Periodic (q l w : ℝ) (u : Jet ℝ) (a : Oscillation) : Prop :=
  0 < w ∧ X₀ D q a.mean ∧ Y D a ∧ 0 < K D a ∧
  ∀ᵐ t ∂dτ, ∀ φ : Field ℝ, Test D φ →
    let v := perturb a t
    let R := fun x k => w * a.dt t x k - lin l u v x k + l * conv v.u v x k
    (∫ x, (R x 0 * φ x 0 + R x 1 * φ x 1) ∂(dx D)) = 0

def Translate (a b : Oscillation) : Prop :=
  ∃ θ : ℝ, ∀ᵐ t ∂dτ, (perturb a t).u =ᵐ[dx D] (perturb b (t+θ)).u

def size (q w₀ w : ℝ) (a : Oscillation) := Xnorm D q a.mean + Ynorm D a + |w-w₀|

theorem analytic_unit (q : ℝ) (b : ℝ → Flow) (l : ℝ) :
    AnalyticFlow Ω q b l ↔ Karman.Wake.AnalyticFlow q b l := Iff.rfl

theorem steady_unit (q l : ℝ) (s : Flow) :
    Steady Ω q l s ↔ Karman.Wake.Steady q l s := Iff.rfl

theorem h1_unit (q l : ℝ) (u : Jet ℝ) : H1 Ω q l u ↔ Karman.Wake.H1 q l u := Iff.rfl

theorem h2_unit (l w : ℝ) (u : Jet ℝ) : H2 Ω l w u ↔ Karman.Wake.H2 l w u := Iff.rfl

theorem K_unit (a : Oscillation) : K Ω a = Karman.Wake.K a := rfl

theorem periodic_unit (q l w : ℝ) (u : Jet ℝ) (a : Oscillation) :
    Periodic Ω q l w u a ↔ Karman.Wake.Periodic q l w u a := Iff.rfl

theorem translate_unit (a b : Oscillation) :
    Translate Ω a b ↔ Karman.Wake.Translate a b := Iff.rfl

theorem size_unit (q w₀ w : ℝ) (a : Oscillation) :
    size Ω q w₀ w a = Karman.Wake.size q w₀ w a := rfl

#print axioms analytic_unit
#print axioms steady_unit
#print axioms h1_unit
#print axioms h2_unit
#print axioms K_unit
#print axioms periodic_unit
#print axioms translate_unit
#print axioms size_unit

end Karman.Wake.Exterior
