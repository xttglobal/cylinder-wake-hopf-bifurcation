import Karman.StreamCenter
import Karman.OpPath
import Karman.LocalImplicit
import Karman.JetRoot
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

namespace Karman.Wake
open Filter Metric
open scoped Topology

/-- Differentiate the selected zero using a new scalar equation at each
base point. The reference lines can vary with the parameter. Their
derivatives are not needed since a null vector detects the same zero. -/
theorem stream_selection {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedSpace 𝕜 E] [IsScalarTower 𝕜 ℂ E]
    (P : 𝕜 → StreamPencil E) (l : 𝕜)
    (h : ContDiffAt 𝕜 1 (fun s => (P s).L) l)
    (hM : ∀ s, (P s).M = (P l).M)
    (hu : ∀ᶠ s in 𝓝 l, ∀ z : ℂ, ‖z‖ < 1 → (∃ x : E, x ≠ 0 ∧ (P s).op z x = 0) →
      selected (P s).scalar = z)
    (ht : ‖selected (P l).scalar‖ < 1)
    (hd : deriv (P l).scalar (selected (P l).scalar) ≠ 0)
    (hc : let A := P l
          let t := selected A.scalar
          (∃ (R : (E →L[ℂ] E) → ℂ) (D : (E →L[ℂ] E) →L[ℂ] ℂ),
      R (A.op t) = 0 ∧ (∀ᶠ T in 𝓝 (A.op t), R T = 0 → ∃ x : E, x ≠ 0 ∧ T x = 0) ∧
      HasStrictFDerivAt R D (A.op t) ∧ D A.M = deriv A.scalar t ∧
      ∀ M, D M = inner ℂ (A.dual (star t)) (M (A.primal t)))) :
    let A := P l
    let t := selected A.scalar
    HasDerivAt (fun s => selected (P s).scalar)
      (-(inner ℂ (A.dual (star t)) (deriv (fun s => (P s).L) l (A.primal t))) /
        deriv A.scalar t) l := by
  intro A t
  obtain ⟨R,D,h0,hnull,hR,hD,hpair⟩ := hc
  obtain ⟨d,hd',he⟩ := op_path P l t h hM
  let ψ := fun s z => R ((P s).op z)
  let φ := fun s => selected (P s).scalar
  have heq : ∀ᶠ x in 𝓝 (l,t), ‖x.2‖ < 1 → ψ x.1 x.2 = 0 → φ x.1 = x.2 := by
    filter_upwards [continuousAt_fst.eventually hu, hd'.hasFDerivAt.continuousAt.eventually hnull]
      with x hx hn
    exact fun hh hz => hx x.2 hh (hn hz)
  have hcomp := (hR.restrictScalars 𝕜).comp (l,t) hd'
  refine local_implicit (j := ψ) (t := φ) hd ht h0 heq _ hcomp ?_
  intro x
  change D (d x) = _
  have hsmul (M : E →L[ℂ] E) : D (x.1 • M) = x.1 • D M := (D.restrictScalars 𝕜).map_smul _ _
  rw [he, map_add, hsmul, map_smul, hD, hpair, smul_eq_mul, mul_comm x.2]

#print axioms stream_selection
end Karman.Wake
