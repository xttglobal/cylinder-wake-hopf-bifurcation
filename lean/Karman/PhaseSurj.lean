import Karman.ReducedJacobian

namespace Karman.Wake

/-- The two phase directions span the complex plane over the reals. -/
theorem phase_surj {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Y →L[ℝ] ℂ) (m : ℂ) (hm : m.re ≠ 0) (a b : Y)
    (ha : P a = -m) (hb : P b = Complex.I) : Function.Surjective P := by
  obtain ⟨e, he⟩ := jacobian_equiv m hm
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
  refine ⟨x • a + y • b, ?_⟩
  rw [map_add, map_smul, map_smul, ha, hb, smul_neg, he]

#print axioms phase_surj

end Karman.Wake
