import Karman.SepStress
import Karman.LowCellsData

/-! # The stress mesh of the separation certificates from the cell table

`notes/lean/factorisation-spec.md` §8. The element mesh of the separation program is the knot pair of the record's
mesh file, the same knots as the cell table `tbl F M`; the facts `SepStress.Mesh` needs (strictly increasing knots,
ξ₀ = 0, θ₀ = 0, θ_nt = π) are fields of `TableOKs`, which the records give (`OKs_of_records`). Positivity of the
numbers of cells: n_t from θ₀ = 0 ≠ π = θ_nt, n_x from a nonempty cell list (any row gives one).
-/

noncomputable section
namespace Karman.Wake
namespace LowCellsData
open LowCells

/-- n_t > 0 from θ₀ = 0 and θ_nt = π. -/
lemma nt_pos_of_OKs {T : Table} {N : Point → Matrix Idx Idx ℝ} {lim Γ : ℝ} (h : TableOKs T N lim Γ) :
    0 < T.nt := by
  rcases Nat.eq_zero_or_pos T.nt with h0 | h0
  · have h1 := h.hbtn
    rw [h0, h.hbt0] at h1
    exact absurd h1.symm Real.pi_pos.ne'
  · exact h0

/-- n_x > 0 when the table has a row. -/
lemma nx_pos_of_OKs {T : Table} {N : Point → Matrix Idx Idx ℝ} {lim Γ : ℝ} (h : TableOKs T N lim Γ)
    (hr : 0 < nrow T) : 0 < T.nx := by
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hr
  obtain ⟨h1, h2, -, -⟩ := h.hbox p.1
  omega

/-- **The stress mesh of a table.** -/
def meshOfOKs {T : Table} {N : Point → Matrix Idx Idx ℝ} {lim Γ : ℝ} (h : TableOKs T N lim Γ)
    (hr : 0 < nrow T) : SepStress.Mesh where
  t₁ := T.bx
  n₁ := T.nx
  t₂ := T.bt
  n₂ := T.nt
  pos₁ := nx_pos_of_OKs h hr
  pos₂ := nt_pos_of_OKs h
  mono₁ := h.hbx
  mono₂ := h.hbt
  zero₁ := h.hbx0
  zero₂ := h.hbt0
  last₂ := h.hbtn

end LowCellsData
end Karman.Wake
