import Karman.CellProduct
import Karman.CellSquare
import Karman.CellQuad
import Karman.CellUnion
import Karman.ForceCells
import Karman.BinderType
import Karman.Statement

namespace Karman.Wake

open MeasureTheory

/-- A profile on disjoint physical rings gives the nine scalar bounds for the
linear stress, or for the quadratic stress with q = δ²/2. -/
theorem force_integrals (s : Fin 9 → Set Point) (z d : ℝ) (a : Fin 9 → ℝ) (q : Point → ℝ)
    (ht : (∑ j, ∫ t, (q t)^2 ∂dx.restrict (s j)) ≤ d^2)
    (data : ∃ h p : Point → ℝ, z = ∑ j, ∫ t, h t ∂dx.restrict (s j) ∧
      ∀ j, 0 ≤ a j ∧ MemLp p 2 (dx.restrict (s j)) ∧ MemLp q 2 (dx.restrict (s j)) ∧
        (∫ t, (p t)^2 ∂dx.restrict (s j)) ≤ (a j)^2 ∧
        ∀ᵐ t ∂dx.restrict (s j), |h t| ≤ ‖p t‖*‖q t‖) :
    binder_type% data in (force_cells z d a) := by
  obtain ⟨h,p,hz,H⟩ := data
  refine ⟨fun j => ∫ t, h t ∂dx.restrict (s j),
    fun j => Real.sqrt (∫ t, (q t)^2 ∂dx.restrict (s j)), hz, ?_,
    cell_square (fun j => dx.restrict (s j)) q d ht⟩
  intro j
  obtain ⟨ha,hp,hq,hp',hh⟩ := H j
  exact cell_product _ _ _ _ _ ha hp hq hp' hh

#print axioms force_integrals
end Karman.Wake
