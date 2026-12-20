import Karman.ExteriorPeriodic
import Karman.GaldiSpectrum
import Karman.PhysicalEnergy

/-! Galdi's oscillation spaces and the projected operator on a planar exterior domain. -/
noncomputable section
namespace Karman.Wake
open MeasureTheory Set Filter
open scoped Topology ContDiff Real
namespace Exterior

abbrev Energy (D : Set Point) := Lp (EuclideanSpace ℝ (Fin 2)) 2 (spacetime D)

/-- Square-integrable solenoidal forcing, periodic with zero temporal mean. -/
def Htime (D : Set Point) (f : ℝ → Field ℝ) :=
  Function.Periodic f (2*π) ∧ MemLp (joint f) 2 (spacetime D) ∧
  (∀ᵐ t ∂dτ, H₂ D (f t)) ∧ (∀ᵐ x ∂(dx D), (∫ t, f t x ∂dτ) = 0)

/-- The graph of (3.21), with the gradient removed by Helmholtz projection. -/
def Qgraph (D : Set Point) (l w : ℝ) (u : Jet ℝ) (a : Oscillation) (f : Energy D) :=
  ∀ᵐ t ∂dτ, ∃ p : Pressure ℝ, D1 D 2 p ∧ ∀ᵐ x ∂(dx D), ∀ k,
    w * a.dt t x k - lin l u (a.W t) x k = f (t,x) k + p.grad x k

end Exterior

/-- G. P. Galdi, On Bifurcating Time-Periodic Flow of a Navier-Stokes Liquid
past a Cylinder, Arch. Ration. Mech. Anal. 222 (2016), Lemma 3.5.
For every exterior domain and background in X, (3.21) is Fredholm of index zero.
The maps e and g identify the two spaces with their velocity classes in
spacetime L². The norm in the domain is the sum of the Sobolev component norms. -/
theorem galdi_oscillatory
    (periodFredholm : ∀ D : Set Point, ExteriorDomain D → ∀ q, admissible q →
      ∀ l w : ℝ, 0 < l → 0 < w → ∀ u : Jet ℝ, Exterior.X D q u →
      ∀ (U V : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
        [NormedAddCommGroup V] [NormedSpace ℝ V]
        (e : U →ₗ[ℝ] Exterior.Energy D) (g : V →ₗᵢ[ℝ] Exterior.Energy D)
        (a : U → Oscillation) (Q : U →ₗ[ℝ] V),
        Function.Injective e →
        (∀ x, Exterior.Y D (a x) ∧ ‖x‖ = Exterior.Ynorm D (a x) ∧
          ⇑(e x) =ᵐ[Exterior.spacetime D] fun y => WithLp.toLp 2 (oscillatory (a x) y)) →
        (∀ b, Exterior.Y D b → ∃ x, ⇑(e x) =ᵐ[Exterior.spacetime D]
          fun y => WithLp.toLp 2 (oscillatory b y)) →
        (∀ v, ∃ f, Exterior.Htime D f ∧ ⇑(g v) =ᵐ[Exterior.spacetime D]
          fun y => WithLp.toLp 2 (joint f y)) →
        (∀ f, Exterior.Htime D f → ∃ v, ⇑(g v) =ᵐ[Exterior.spacetime D]
          fun y => WithLp.toLp 2 (joint f y)) →
        (∀ x, Exterior.Qgraph D l w u (a x) (g (Q x))) →
        Continuous Q ∧ IsClosed (Set.range Q) ∧ FiniteDimensional ℝ (LinearMap.ker Q) ∧
        FiniteDimensional ℝ (V ⧸ LinearMap.range Q) ∧
        Module.finrank ℝ (V ⧸ LinearMap.range Q) = Module.finrank ℝ (LinearMap.ker Q))
    {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l w q : ℝ) (u : Jet ℝ) (hq : admissible q) (hl : 0 < l) (hw : 0 < w) (hu : X q u)
    (e : U →ₗ[ℝ] EnergySpace) (g : V →ₗᵢ[ℝ] EnergySpace)
    (a : U → Oscillation) (Q : U →ₗ[ℝ] V)
    (he : Function.Injective e)
    (ha : ∀ x, Y (a x) ∧ ‖x‖ = Ynorm (a x) ∧
      ⇑(e x) =ᵐ[spacetime] fun y => WithLp.toLp 2 (oscillatory (a x) y))
    (ho : ∀ b, Y b → ∃ x, ⇑(e x) =ᵐ[spacetime] fun y => WithLp.toLp 2 (oscillatory b y))
    (hf : ∀ v, ∃ f, Exterior.Htime Ω f ∧ ⇑(g v) =ᵐ[spacetime] fun y => WithLp.toLp 2 (joint f y))
    (hg : ∀ f, Exterior.Htime Ω f → ∃ v, ⇑(g v) =ᵐ[spacetime] fun y => WithLp.toLp 2 (joint f y))
    (hQ : ∀ x, Exterior.Qgraph Ω l w u (a x) (g (Q x))) :
    FiniteDimensional ℝ (V ⧸ LinearMap.range Q) ∧
    Module.finrank ℝ (V ⧸ LinearMap.range Q) = Module.finrank ℝ (LinearMap.ker Q) :=
  (periodFredholm Ω unit_exterior q hq l w hl hw u hu U V e g a Q he ha ho hf hg hQ).2.2.2

#print axioms galdi_oscillatory
end Karman.Wake
