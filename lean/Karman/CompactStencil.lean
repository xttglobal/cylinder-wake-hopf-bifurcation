import Mathlib.Data.Fintype.Prod

namespace Karman.Wake

/-- The distinct indices reached by the eight-by-eight compact stencil. -/
noncomputable def compactStencil {ι : Type} [DecidableEq ι] (idx : Fin 8 × Fin 8 → ι) : Finset ι :=
  Finset.univ.image idx

theorem compact_stencil {ι : Type} [DecidableEq ι] (idx : Fin 8 × Fin 8 → ι) :
    (compactStencil idx).card ≤ 64 := by
  unfold compactStencil
  exact Finset.card_image_le.trans (by simp)

theorem compact_outside {ι : Type} [DecidableEq ι] (idx : Fin 8 × Fin 8 → ι)
    {E : Type} [Zero E] (v : ι → E) (h : ∀ i, v i ≠ 0 → ∃ p, idx p = i)
    (i : ι) (hi : i ∉ compactStencil idx) : v i = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ := h i hne
  exact hi (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)

#print axioms compact_stencil
#print axioms compact_outside

end Karman.Wake
