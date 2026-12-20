import Karman.BaseFlow
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Theorem A. The two-dimensional wake behind the unit disc

Coordinates are Galdi's, so the steady disturbance has wall value e₁. Representatives
carry their derivatives explicitly. All equations between spatial fields are a.e.
Pressure occurs only through its gradient in the equations and the topology.
-/
noncomputable section
namespace Karman.Wake
open MeasureTheory Set Filter
open scoped Topology ContDiff Real ComplexConjugate

abbrev Point := ℝ × ℝ
abbrev Idx := Fin 2
abbrev Field (𝕜 : Type) := Point → Idx → 𝕜
def radius (x : Point) := Real.sqrt (x.1^2 + x.2^2)
def Ω := {x : Point | 1 < radius x}
def dx : Measure Point := volume.restrict Ω
def I := Icc (23.44 : ℝ) 23.49
def J := Icc (23.4608 : ℝ) 23.4671
def admissible (q : ℝ) := 1 < q ∧ q < 6/5
def axis (i : Idx) : Point := if i = 0 then (1,0) else (0,1)
def e₁ (i : Idx) : ℝ := if i = 0 then 1 else 0
def partialD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Idx) (f : Point → E) (x : Point) := fderiv ℝ f x (axis i)

structure Jet (𝕜 : Type) where
  u : Field 𝕜
  d : Idx → Field 𝕜
  dd : Idx → Idx → Field 𝕜
structure Pressure (𝕜 : Type) where
  p : Point → 𝕜
  grad : Field 𝕜
structure Flow where
  vel : Jet ℝ
  pr : Pressure ℝ

variable {𝕜 : Type} [RCLike 𝕜]
def Weak (i : Idx) (f g : Point → 𝕜) (S : Set Point := Ω) : Prop :=
  LocallyIntegrableOn f S dx ∧ LocallyIntegrableOn g S dx ∧
  ∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    (∫ x, partialD i φ x • f x ∂dx) = -(∫ x, φ x • g x ∂dx)

def Derivatives (v : Jet 𝕜) : Prop :=
  (∀ i k, Weak i (fun x => v.u x k) (fun x => v.d i x k)) ∧
  ∀ i j k, Weak i (fun x => v.d j x k) (fun x => v.dd i j x k)

/-- Integration by parts through the wall for the zero extension of v − b. -/
def Trace (v : Jet 𝕜) (b : Idx → 𝕜) : Prop :=
  ∀ i k, Weak i (fun x => v.u x k - b k) (fun x => v.d i x k) univ

def Solenoidal (v : Jet 𝕜) := ∀ᵐ x ∂dx, v.d 0 x 0 + v.d 1 x 1 = 0
def D1 (q : ℝ) (p : Pressure 𝕜) : Prop :=
  (∀ i, Weak i p.p (fun x => p.grad x i)) ∧ MemLp p.grad (.ofReal q) dx

/-- Six coordinates defining Galdi's space. Finite products use equivalent sum norms. -/
def Xcoords (q : ℝ) (v : Jet ℝ) : List (ℝ × (Point → ℝ)) :=
  let ids : List Idx := [0,1]
  [(2*q/(2-q), fun x => v.u x 1)] ++
  ids.flatMap fun i => [(3*q/(3-2*q), fun x => v.u x i),
      (q, fun x => v.d i x 1), (q, fun x => v.d 0 x i)] ++
    ids.flatMap fun j => [(3*q/(3-q), fun x => v.d i x j)] ++
      ids.map fun k => (q, fun x => v.dd i j x k)

def X (q : ℝ) (v : Jet ℝ) :=
  Derivatives v ∧ ∀ a ∈ Xcoords q v, MemLp a.2 (.ofReal a.1) dx
def X₀ (q : ℝ) (v : Jet ℝ) := X q v ∧ Solenoidal v ∧ Trace v 0
def Xnorm (q : ℝ) (v : Jet ℝ) :=
  ((Xcoords q v).map fun a => lpNorm a.2 (.ofReal a.1) dx).sum

/-- Zero off the Lᵖ domain. Analyticity is required where membership holds locally. -/
def LpRep (p : ℝ) (f : Point → ℝ) : Lp ℝ (.ofReal p) dx := by
  classical
  exact if h : MemLp f (.ofReal p) dx then h.toLp f else 0

def AnalyticLp (p : ℝ) (f : ℝ → Point → ℝ) (l : ℝ) : Prop :=
  ∃ hp : 1 ≤ ENNReal.ofReal p, letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp⟩
                               AnalyticAt ℝ (fun t => LpRep p (f t)) l

def AnalyticFlow (q : ℝ) (b : ℝ → Flow) (l : ℝ) : Prop :=
  (∀ i, AnalyticLp q (fun t x => (b t).pr.grad x i) l) ∧
  ∀ k : ℕ, let c := fun t => (Xcoords q (b t).vel)[k]?.getD (1,0)
           AnalyticLp (c l).1 (fun t => (c t).2) l

def lap (v : Jet 𝕜) (x : Point) (k : Idx) := v.dd 0 0 x k + v.dd 1 1 x k
def conv (u : Field 𝕜) (v : Jet 𝕜) (x : Point) (k : Idx) :=
  u x 0 * v.d 0 x k + u x 1 * v.d 1 x k

def Steady (q l : ℝ) (s : Flow) : Prop :=
  X q s.vel ∧ D1 q s.pr ∧ Solenoidal s.vel ∧ Trace s.vel e₁ ∧
  Tendsto s.vel.u (comap radius atTop) (𝓝 0) ∧
  ∀ᵐ x ∂dx, ∀ k, lap s.vel x k + l * (s.vel.d 0 x k - conv s.vel.u s.vel x k) = s.pr.grad x k

def Symmetric (v : Jet ℝ) :=
  ∀ᵐ x ∂dx, v.u (x.1,-x.2) 0 = v.u x 0 ∧ v.u (x.1,-x.2) 1 = -v.u x 1

/-- Before projection. Both convection terms have a minus sign. -/
def lin (l : ℝ) (u : Jet ℝ) (v : Jet 𝕜) : Field 𝕜 := fun x k =>
  lap v x k + (l : 𝕜) * (v.d 0 x k - conv (fun y i => (u.u y i : 𝕜)) v x k -
    (v.u x 0 * (u.d 0 x k : 𝕜) + v.u x 1 * (u.d 1 x k : 𝕜)))

def H1 (q l : ℝ) (u : Jet ℝ) :=
  ∀ v : Jet ℝ, X₀ q v → ∀ p : Pressure ℝ, D1 q p → lin l u v =ᵐ[dx] p.grad → v.u =ᵐ[dx] 0

def sq (v : Idx → ℝ) := v 0 ^ 2 + v 1 ^ 2
def correction (l : ℝ) (u : Jet ℝ) : Field ℝ := fun x => -u.u (-x) - baseFlow l x
def correctionGrad (l : ℝ) (u : Jet ℝ) (i : Idx) : Field ℝ := fun x =>
  u.d i (-x) - partialD i (baseFlow l) x

def WakeBounds (l : ℝ) (u : Jet ℝ) : Prop :=
  let near := dx.restrict {x | radius x < 1600}
  let G := correctionGrad l u
  (∀ i, MemLp (G i) 2 near) ∧
  Real.sqrt (∫ x, sq (G 0 x) + sq (G 1 x) ∂near) < 1.437e-8 ∧
  ∀ᵐ x ∂dx, 1600 < radius x → Real.sqrt (sq (correction l u x)) ≤ 3.045e-7

def SteadyBranch (b : ℝ → Flow) : Prop :=
  ∀ l ∈ I, Symmetric (b l).vel ∧ WakeBounds l (b l).vel ∧
    ∀ q, admissible q → AnalyticFlow q b l ∧ (∀ᶠ t in 𝓝 l, Steady q t (b t)) ∧ H1 q l (b l).vel

/-- The disturbance tends to zero at infinity uniformly over the whole branch.
The reflection from Galdi's disturbance to the wake coordinates preserves radius and norm. -/
def UniformDecay (b : ℝ → Flow) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ l ∈ I, ∀ x, R < radius x → ‖(b l).vel.u x‖ < ε

def Test (f : Field 𝕜) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
  ∀ x, partialD 0 f x 0 + partialD 1 f x 1 = 0

def H₂ (f : Field 𝕜) : Prop :=
  MemLp f 2 dx ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : Field 𝕜, Test φ ∧ lpNorm (f - φ) 2 dx < ε

/-- The velocity domain: H² jets with zero wall trace whose gradients are L²-limits of
gradients of compact solenoidal tests. The wall trace is required separately because in
two dimensions gradient approximation alone does not fix a constant wall value. -/
def Z (v : Jet 𝕜) : Prop :=
  Derivatives v ∧ MemLp v.u 2 dx ∧ (∀ i, MemLp (v.d i) 2 dx) ∧
  (∀ i j, MemLp (v.dd i j) 2 dx) ∧
  (∀ ε : ℝ, 0 < ε → ∃ φ : Field 𝕜, Test φ ∧ ∀ i, lpNorm (v.d i - partialD i φ) 2 dx < ε) ∧
  Trace v 0

/-- Graph of A − z on H₂, with the Helmholtz gradient written explicitly. -/
def Shifted (l : ℝ) (u : Jet ℝ) (z : ℂ) (v : Jet ℂ) (f : Field ℂ) : Prop :=
  Z v ∧ H₂ v.u ∧ H₂ f ∧ ∃ p : Pressure ℂ, D1 2 p ∧
  ∀ᵐ x ∂dx, ∀ k, lin l u v x k - z * v.u x k = f x k + p.grad x k

def Simple (l : ℝ) (u : Jet ℝ) (z : ℂ) : Prop :=
  ∃ v, Shifted l u z v 0 ∧ ¬ v.u =ᵐ[dx] 0 ∧
    (∀ w, Shifted l u z w 0 → ∃ c : ℂ, w.u =ᵐ[dx] c • v.u) ∧
    ¬ ∃ w, Shifted l u z w v.u

def Resolvent (l : ℝ) (u : Jet ℝ) (z : ℂ) : Prop :=
  (∀ f, H₂ f → ∃ v, Shifted l u z v f) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ v f, Shifted l u z v f → lpNorm v.u 2 dx ≤ C * lpNorm f 2 dx) ∧
  ∀ v w f, Shifted l u z v f → Shifted l u z w f → v.u =ᵐ[dx] w.u

def H2 (l w : ℝ) (u : Jet ℝ) : Prop :=
  0 < w ∧ Simple l u (w * Complex.I) ∧
    ∀ k : ℕ, 2 ≤ k → Resolvent l u (k * (w * Complex.I))

def Crossing (b : ℝ → Flow) (μ : ℝ → ℂ) (l w : ℝ) : Prop :=
  (∀ t ∈ J, Simple t (b t).vel (μ t) ∧ Simple t (b t).vel (conj (μ t)) ∧
    0 < (μ t).im ∧ DifferentiableAt ℝ μ t ∧ 0.007 < (deriv μ t).re) ∧
  l ∈ J ∧ μ l = w * Complex.I ∧ (∀ t ∈ J, (μ t).re = 0 ↔ t = l) ∧
  (∀ t ∈ J, 0 < (μ t).re ↔ l < t) ∧ H2 l w (b l).vel ∧ (deriv μ l).re ≠ 0 ∧
  l ∈ Ioo 23.4639607 23.4639762 ∧ w ∈ Ioo 8.5560509 8.5560587 ∧
  2*l ∈ Ioo 46.9279214 46.9279524

structure Oscillation where
  mean : Jet ℝ
  W : ℝ → Jet ℝ
  dt : ℝ → Field ℝ

def dτ : Measure ℝ := volume.restrict (Icc 0 (2*π))
def spacetime := dτ.prod dx
def joint (v : ℝ → Field ℝ) (y : ℝ × Point) := v y.1 y.2
def oscillatory (a : Oscillation) := joint fun t => (a.W t).u
def Y (a : Oscillation) : Prop :=
  Function.Periodic a.W (2*π) ∧ Function.Periodic a.dt (2*π) ∧
  (∀ᵐ t ∂dτ, Z (a.W t) ∧ H₂ (a.W t).u ∧ H₂ (a.dt t)) ∧
  MemLp (oscillatory a) 2 spacetime ∧ MemLp (joint a.dt) 2 spacetime ∧
  (∀ i, MemLp (joint fun t => (a.W t).d i) 2 spacetime) ∧
  (∀ i j, MemLp (joint fun t => (a.W t).dd i j) 2 spacetime) ∧
  ∀ᵐ x ∂dx, (∫ t, (a.W t).u x ∂dτ) = 0 ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ (2*π) →
      (∫ t, deriv φ t • (a.W t).u x ∂dτ) = -(∫ t, φ t • a.dt t x ∂dτ)

def Ynorm (a : Oscillation) :=
  lpNorm (oscillatory a) 2 spacetime + lpNorm (joint a.dt) 2 spacetime +
  ∑ i, (lpNorm (joint fun t => (a.W t).d i) 2 spacetime +
    ∑ j, lpNorm (joint fun t => (a.W t).dd i j) 2 spacetime)

def K (a : Oscillation) := (∫ y, sq (oscillatory a y) ∂spacetime) / (4*π)
def St (l w : ℝ) := w / (π*l)
def ReD (l : ℝ) := 2*l
def perturb (a : Oscillation) (t : ℝ) : Jet ℝ :=
  ⟨a.mean.u + (a.W t).u, a.mean.d + (a.W t).d, a.mean.dd + (a.W t).dd⟩

/-- Projected equation, tested against compact solenoidal fields to eliminate pressure. -/
def Periodic (q l w : ℝ) (u : Jet ℝ) (a : Oscillation) : Prop :=
  0 < w ∧ X₀ q a.mean ∧ Y a ∧ 0 < K a ∧
  ∀ᵐ t ∂dτ, ∀ φ : Field ℝ, Test φ →
    let v := perturb a t
    let R := fun x k => w * a.dt t x k - lin l u v x k + l * conv v.u v x k
    (∫ x, (R x 0 * φ x 0 + R x 1 * φ x 1) ∂dx) = 0

def Translate (a b : Oscillation) : Prop :=
  ∃ θ : ℝ, ∀ᵐ t ∂dτ, (perturb a t).u =ᵐ[dx] (perturb b (t+θ)).u
def size (q w₀ w : ℝ) (a : Oscillation) := Xnorm q a.mean + Ynorm a + |w-w₀|

def Family (q : ℝ) (b : ℝ → Flow) (l w : ℝ) : Prop :=
  ∃ (P : ℝ → Oscillation) (W : ℝ → ℝ) (δ η : ℝ), 0 < δ ∧ 0 < η ∧
    W l = w ∧ K (P l) = 0 ∧ Tendsto (fun t => size q w (W t) (P t)) (𝓝[>] l) (𝓝 0) ∧
    (∀ t ∈ Ioo l (l+δ), Periodic q t (W t) (b t).vel (P t) ∧ size q w (W t) (P t) < η) ∧
    (∀ t f a, |t-l| < δ → size q w f a < η → Periodic q t f (b t).vel a →
      l < t ∧ f = W t ∧ Translate a (P t)) ∧
    StrictMonoOn W (Icc l (l+δ)) ∧ StrictMonoOn (fun r => St r (W r)) (Icc l (l+δ)) ∧
    StrictAntiOn (fun r => 2*π / W r) (Icc l (l+δ)) ∧
    ∃ s v e : ℝ, HasDerivWithinAt (fun r => St (r/2) (W (r/2))) s (Ici (ReD l)) (ReD l) ∧
      HasDerivWithinAt W v (Ici l) l ∧ HasDerivWithinAt (K ∘ P) e (Ici l) l ∧
      s ∈ Ioo 0.001342 0.006739 ∧ v ∈ Ioo 0.5625 1.3581 ∧ e ∈ Ioo 17.87 51.40 ∧
      -- PROVED §8, item 3: λ_σ, ω_σ at σ = 0, σ = |a|² the squared amplitude of the first harmonic for the
      -- eigenfunction of L² norm p (the fitted p of assembly A14), i.e. dK/dσ = p²/4 at σ = 0.
      ∃ (Lσ Wσ : ℝ → ℝ) (Pσ : ℝ → Oscillation) (a c p : ℝ),
        Lσ 0 = l ∧ Wσ 0 = w ∧ HasDerivAt Lσ a 0 ∧ HasDerivAt Wσ c 0 ∧
        (∀ᶠ σ in 𝓝[>] 0, P (Lσ σ) = Pσ σ ∧ W (Lσ σ) = Wσ σ) ∧
        HasDerivWithinAt (fun σ => K (Pσ σ)) (p ^ 2 / 4) (Ici 0) 0 ∧
        p ∈ Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186) ∧
        a ∈ Ioo 0.01584 0.04542 ∧ c ∈ Ioo 0.01375 0.03341

/-- Conclusions (i)–(iii) of the revised Theorem A. The real parameter here is
the radius Reynolds number. Multiplication by two preserves both strict
monotonicity assertions in (iii). The hypotheses appear in Main.lean. -/
def CylinderWake : Prop :=
  ∃ (b : ℝ → Flow) (μ : ℝ → ℂ) (l w : ℝ), SteadyBranch b ∧ UniformDecay b ∧ Crossing b μ l w ∧
    (deriv μ l).re ∈ Ioo 0.09567 0.09870 ∧ (deriv μ l).im ∈ Ioo 0.39844 0.40147 ∧
    St l w ∈ Ioo 0.11607050 0.11607069 ∧ ∀ q, admissible q → Family q b l w

end Karman.Wake
