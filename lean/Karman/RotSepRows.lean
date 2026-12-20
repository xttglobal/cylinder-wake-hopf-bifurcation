import Karman.RotSep

/-! # The row count of the k = 12 record as a data fact

`rotCore_of_sep` needs `0 < nrow (tbl F M)`. `nrow` is `Σ_c r_c` over the cells of the record (`RowIdx` is
`Σ c, Fin r_c`), so it is positive as soon as one record has `r > 0`. That is a Boolean fact about the pinned file,
`rowsB F.cells = true`, checked by the compiled guard below on the file with the k = 12 digest (138 rows), never
evaluated by the kernel; it enters a theorem as the data hypothesis `RowFacts F`, like `RecordFacts`.

`rotCore_of_sep_rows` is `rotCore_of_sep` with `RowFacts F` in place of `0 < nrow (tbl F M)`.
-/

noncomputable section
namespace Karman.Wake
namespace LowCellsData
open CellData LowCells

/-- Some record carries a row. -/
def rowsB (cs : List CellRec) : Bool := cs.any fun c => decide (0 < c.r)

/-- **The row fact** of a pinned cell file (a fact about one particular string; compiled guard below). -/
def RowFacts {k : ℕ} {par : Bool} (F : CellFile k par) : Prop := rowsB F.cells = true

theorem nrow_pos_of_rowsB {cs : List CellRec} (kn : List ℚ × List ℚ) (h : rowsB cs = true) :
    0 < nrow (tblOf cs kn) := by
  obtain ⟨c, hc, hr⟩ := List.any_eq_true.1 h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hr' : 0 < (certOf cs[i]).r := by simpa [certOf] using hr
  have : Nonempty (RowIdx (tblOf cs kn)) := ⟨⟨⟨i, hi⟩, ⟨0, hr'⟩⟩⟩
  exact Fintype.card_pos

theorem nrow_pos_of_rowFacts {k : ℕ} (F : CellFile k true) (M : MeshFile (meshSep k)) (h : RowFacts F) :
    0 < nrow (tbl F M) :=
  nrow_pos_of_rowsB M.knots h

/-- **`rotCore` from the k = 12 records**, with the row count as a data fact. -/
theorem rotCore_of_sep_rows (F : CellFile 12 true) (M : MeshFile (meshSep 12)) (hD : RecordFacts F M)
    (hR : RowFacts F) (hC : CellCertified 12 F M) (hfar : FarCertified 12) (hP : PoincHigh)
    (hSe : SepCertified12 F M true) (hSo : SepCertified12 F M false) : Freq.rotCore VK.Feature :=
  rotCore_of_sep F M hD hC hfar hP (nrow_pos_of_rowFacts F M hR) hSe hSo

/-! ## Guard (compiled evaluation through `include_str`; no theorem depends on this string) -/

private def recs12 : String := include_str "../../data/cells/cells-12e.txt"

-- The guarded string is the pinned k = 12 file.
#guard Sha256.hex recs12.toUTF8 == cellDigest 12 true
-- `RowFacts F` for k = 12, and the row count 138.
#guard rowsB ((parseCells recs12).getD [])
#guard (((parseCells recs12).getD []).map CellRec.r).sum == 138
-- Control, guarded negated: the records with their row-carrying cells removed.
#guard !rowsB (((parseCells recs12).getD []).filter fun c => c.r = 0)

end LowCellsData
end Karman.Wake

#print axioms Karman.Wake.LowCellsData.nrow_pos_of_rowFacts
#print axioms Karman.Wake.LowCellsData.rotCore_of_sep_rows
