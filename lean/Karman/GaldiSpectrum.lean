import Karman.ExteriorSpaces
import Karman.Obstacle
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! The spectral alternative on the imaginary axis for an exterior domain. -/
noncomputable section
namespace Karman.Wake
open MeasureTheory Set Filter
open scoped Topology

namespace Exterior

def spectrum (D : Set Point) (l : ℝ) (u : Jet ℝ) := {z : ℂ | ¬ Resolvent D l u z}

def imaginarySpectrum (D : Set Point) (l : ℝ) (u : Jet ℝ) :=
  {z : ℂ | z ∈ spectrum D l u ∧ z.re = 0 ∧ z ≠ 0}

/-- Successive applications of the shifted graph, terminating at zero in L². -/
def rootChain (D : Set Point) (l : ℝ) (u : Jet ℝ) (z : ℂ) : ℕ → Field ℂ → Prop
  | 0, f => f =ᵐ[dx D] 0
  | n+1, f => ∃ (v : Jet ℂ) (g : Field ℂ),
      f =ᵐ[dx D] v.u ∧ Shifted D l u z v g ∧ rootChain D l u z n g

def algebraicSpace (D : Set Point) (l : ℝ) (u : Jet ℝ) (z : ℂ) :=
  Submodule.span ℂ {x : Lp (Idx → ℂ) 2 (dx D) | ∃ n, rootChain D l u z n (⇑x)}

end Exterior

/-- The input is G. P. Galdi, On Bifurcating Time-Periodic Flow of a Navier-Stokes
Liquid past a Cylinder, Arch. Ration. Mech. Anal. 222 (2016), Proposition 3.3.
For (3.5) we use the linearization identified with it in (3.18), with both
convective terms subtracted. Only the eigenvalue conclusion is needed here. -/
theorem galdi_harmonic
    (galdi : ∀ D : Set Point, ExteriorDomain D → ∀ q, admissible q →
      ∀ l : ℝ, 0 < l → ∀ u : Jet ℝ, Exterior.X D q u →
      (Exterior.imaginarySpectrum D l u).Countable ∧
      (∀ z ∈ Exterior.imaginarySpectrum D l u,
        (∃ v, Exterior.Shifted D l u z v 0 ∧ ¬ v.u =ᵐ[Exterior.dx D] 0) ∧
        (∀ᶠ y in 𝓝[≠] z, y ∉ Exterior.spectrum D l u) ∧
        FiniteDimensional ℂ (Exterior.algebraicSpace D l u z)) ∧
      (∀ z : ℂ, AccPt z (Filter.principal (Exterior.imaginarySpectrum D l u)) → z = 0))
    {b : ℝ → Flow} (steady : SteadyBranch b) {l : ℝ} (hl : l ∈ J)
    {z : ℂ} (hz : z.re = 0) (hi : 0 < z.im) (k : ℕ) (hk : 2 ≤ k)
    (hkern : ∀ v, Shifted l (b l).vel (k*z) v 0 → v.u =ᵐ[dx] 0) :
    Resolvent l (b l).vel (k*z) := by
  have hI : l ∈ I := ⟨le_trans (by norm_num) hl.1, le_trans hl.2 (by norm_num)⟩
  have hx := ((steady l hI).2.2 1.1 (by norm_num [admissible])).2.1.self_of_nhds.1
  have spec := galdi Ω unit_exterior 1.1 (by norm_num [admissible]) l
    (lt_of_lt_of_le (by norm_num) hl.1) (b l).vel hx
  by_contra hn
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzne : z ≠ 0 := by
    intro e
    rw [e, Complex.zero_im] at hi
    exact lt_irrefl _ hi
  have hmem : k*z ∈ Exterior.imaginarySpectrum Ω l (b l).vel :=
    ⟨hn, by simp [Complex.mul_re, hz], mul_ne_zero hk' hzne⟩
  obtain ⟨v,hv,hne⟩ := (spec.2.1 _ hmem).1
  exact hne (hkern v hv)

#print axioms galdi_harmonic
end Karman.Wake
