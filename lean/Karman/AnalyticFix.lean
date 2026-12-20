import Karman.CorrectedAt
import Mathlib.Analysis.Analytic.Constructions

/-! Joint analyticity of the correction, following Karman/OrthoAnalytic.lean
and Karman/SchurTrial.lean. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Use the equivalence at the base point to reduce inversion between
two Banach spaces to inversion in the algebra of endomorphisms. -/
private theorem analytic_solve_near {P F G : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (A : P → F →L[ℂ] G) (b : P → G) (p₀ : P)
    (hA : AnalyticAt ℂ A p₀) (hb : AnalyticAt ℂ b p₀)
    (h : Function.Bijective (A p₀)) :
    AnalyticAt ℂ (fun p => (A p).inverse (b p)) p₀ ∧
      ∀ᶠ p in 𝓝 p₀, (A p).IsInvertible := by
  let e := ContinuousLinearEquiv.ofBijective (A p₀)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
  let B := fun p => e.symm.toContinuousLinearMap.comp (A p)
  have hB : AnalyticAt ℂ B p₀ :=
    ((ContinuousLinearMap.compL ℂ F G F e.symm.toContinuousLinearMap).analyticAt _).comp hA
  have hu : IsUnit (B p₀) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr (e.symm.bijective.comp h)
  constructor
  · have hi : AnalyticAt ℂ (fun p => Ring.inverse (B p)) p₀ :=
      (analyticOnNhd_inverse (𝕜 := ℂ) (B p₀) hu).comp hB
    have he := (e.symm.toContinuousLinearMap.analyticAt _).comp hb
    simp only [ContinuousLinearMap.inverse_eq_ringInverse e, ContinuousLinearMap.comp_apply]
    exact ((ContinuousLinearMap.id ℂ (F →L[ℂ] F)).analyticAt_bilinear _).comp₂ hi he
  · have hnear : ∀ᶠ p in 𝓝 p₀, IsUnit (B p) :=
      hB.continuousAt (Units.isOpen.mem_nhds hu)
    filter_upwards [hnear] with p hp
    exact (ContinuousLinearMap.isInvertible_equiv_comp (e := e.symm)).mp
      ⟨ContinuousLinearEquiv.ofUnit hp.unit, rfl⟩

/-- The correction depends analytically on both the operator and the trial
where the operator between the two orthogonal complements is bijective. -/
theorem analytic_fix {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (u z U : E) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y) :
    AnalyticAt ℂ (fun p : (E →L[ℂ] E) × E => corrected p.1 u z p.2) (L,U) := by
  let X := (innerSL ℂ u).ker
  let Y := (innerSL ℂ z).ker
  let Q₀ := ContinuousLinearMap.id ℂ E - (innerSL ℂ z).smulRight z
  let Q : E →L[ℂ] Y := Q₀.codRestrict Y (by
    intro v
    change inner ℂ z (v - inner ℂ z v • z) = 0
    simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz])
  let A := fun p : (E →L[ℂ] E) × E => Q.comp (p.1.comp X.subtypeL)
  let b := fun p : (E →L[ℂ] E) × E => Q (p.1 p.2)
  have hL : Function.Bijective (A (L, U)) := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro y
    obtain ⟨x, ⟨hx, he⟩, huniq⟩ := h y y.property
    refine ⟨⟨x, hx⟩, Subtype.ext he, ?_⟩
    intro v hv
    exact Subtype.ext (huniq v ⟨v.property, congrArg Y.subtypeL hv⟩)
  have hA : AnalyticAt ℂ A (L, U) :=
    ((ContinuousLinearMap.compL ℂ X E Y Q).analyticAt _).comp
      ((((ContinuousLinearMap.compL ℂ X E E).flip X.subtypeL).analyticAt _).comp analyticAt_fst)
  have hb : AnalyticAt ℂ b (L, U) :=
    (Q.analyticAt _).comp ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).analyticAt_bilinear _)
  obtain ⟨hx, hnear⟩ := analytic_solve_near A b (L, U) hA hb hL
  refine (analyticAt_snd.sub ((X.subtypeL.analyticAt _).comp hx)).congr ?_
  filter_upwards [hnear] with p hp
  have honto (y : E) (hy : inner ℂ z y = 0) :
      ∃! x, inner ℂ u x = 0 ∧ p.1 x - inner ℂ z (p.1 x) • z = y := by
    obtain ⟨x, hx', hu⟩ :=
      (Function.bijective_iff_existsUnique _).mp hp.bijective (⟨y, hy⟩ : Y)
    refine ⟨x, ⟨x.property, congrArg Y.subtypeL hx'⟩, ?_⟩
    rintro v ⟨hv, he⟩
    exact congrArg X.subtypeL (hu ⟨v, hv⟩ (Subtype.ext he))
  obtain ⟨ha, c, hc⟩ := corrected_at p.1 u z p.2 hz honto
  let x : X := ⟨p.2 - corrected p.1 u z p.2, ha⟩
  have he : (A p).inverse (b p) = x := by
    apply hp.inverse_apply_eq.mpr
    change Q (p.1 p.2) = Q (p.1 (p.2 - corrected p.1 u z p.2))
    have hq : Q (c • z) = 0 := by
      apply Subtype.ext
      change c • z - inner ℂ z (c • z) • z = (0 : E)
      simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
    rw [map_sub, map_sub, hc, hq, sub_zero]
  exact (congrArg (fun v : X => p.2 - X.subtypeL v) he).trans (sub_sub_cancel _ _)

#print axioms analytic_solve_near
#print axioms analytic_fix

end Karman.Wake
