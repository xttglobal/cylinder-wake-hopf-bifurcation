import Karman.LowCellsData
import Karman.SepRows
import Karman.FactorClause

/-! # `rotCore` from the k = 12 records and the two sector representations

`notes/lean/factorisation-spec.md` §7 item 5. With Stress := `VK.Feature` and P := `VK.em` (a linear isometry),
`Freq.rotCore` follows from
* the lower clause from the cell records (`rotCore_lower_of_records_lam`, rows Λ = `lam1 (tbl F M) hθ (kapK 12)`);
* the two sector representations on the same rows: for every a there is T ∈ Feature with
  ⟪a, Λ₀ w⟫ ± ⟪a, Λ₀ (reflV w)⟫ = ⟪T, em w⟫ for all w and ‖T‖² ≤ U·2‖a‖², where Λ₀ = `lam0 (tbl F M) hθ (kapK 12)`.
  The + sign is the +1 sector of `reflV` (program parity 'o', U = `rotUpper 12 false`), the − sign the −1 sector
  (program parity 'e', U = `rotUpper 12 true`): `fem.py` l. 33 and the RESUME trap on parity names;
* the data fact `0 < nrow (tbl F M)` (the k = 12 record has 138 rows; to be added to the guards).
The two sector representations are what the records sep-12e/o.txt certify (∀ x ∃ y, spec §6); their discharge
from `SepCertified 12 par` and the stress fields (`HQGeneral`, `SepFields12`) is the next step. Until then they are
(c) hypotheses of this theorem.
-/

noncomputable section
namespace Karman.Wake
namespace LowCellsData
open VK LowCells CellData

/-- **`rotCore Feature` from the k = 12 records and the two sector representations.** -/
theorem rotCore_of_records (F : CellFile 12 true) (M : MeshFile (meshSep 12)) (hD : RecordFacts F M)
    (hC : CellCertified 12 F M) (hfar : FarCertified 12) (hP : PoincHigh)
    (hθ : ∀ c, -Real.pi < LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) ∧
      LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) + LogPolar.boxB (tbl F M).bt ((tbl F M).box c) ≤ Real.pi)
    (hrow : 0 < nrow (tbl F M))
    (hplus : ∀ a : EuclideanSpace ℂ (Fin (nrow (tbl F M))), ∃ T : Feature,
      (∀ w, inner ℂ a (lam0 (tbl F M) hθ (Freq.kapK 12) w) +
          inner ℂ a (lam0 (tbl F M) hθ (Freq.kapK 12) (reflV (Freq.kapK 12) w)) =
        inner ℂ T (em (Freq.kapK 12) w)) ∧ ‖T‖ ^ 2 ≤ rotUpper 12 false * (2 * ‖a‖ ^ 2))
    (hminus : ∀ b : EuclideanSpace ℂ (Fin (nrow (tbl F M))), ∃ T : Feature,
      (∀ w, inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK 12) w) -
          inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK 12) (reflV (Freq.kapK 12) w)) =
        inner ℂ T (em (Freq.kapK 12) w)) ∧ ‖T‖ ^ 2 ≤ rotUpper 12 true * (2 * ‖b‖ ^ 2)) :
    Freq.rotCore Feature := by
  refine ⟨nrow (tbl F M) + nrow (tbl F M), lam1 (tbl F M) hθ (Freq.kapK 12),
    (em (Freq.kapK 12)).toContinuousLinearMap, ?_, fun v => le_of_eq ((em (Freq.kapK 12)).norm_map v),
    rotCore_lower_of_records_lam F M hD hC hfar hP hθ, ?_⟩
  · refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, fun h => ?_⟩
    have := congrArg (fun x : EuclideanSpace ℂ (Fin (nrow (tbl F M) + nrow (tbl F M))) => x ⟨0, by omega⟩) h
    simp at this
  · refine Parity.rotClause_of_rep _ _ _ fun x => ?_
    obtain ⟨T, hT, hN⟩ := Parity.rep_joined (reflV (Freq.kapK 12)) (reflV_reflV (Freq.kapK 12))
      (em (Freq.kapK 12)) (lam0 (tbl F M) hθ (Freq.kapK 12)) (rotUpper 12 false) (rotUpper 12 true)
      hplus hminus x
    refine ⟨T, fun w => hT w, ?_⟩
    rw [max_comm]; exact hN

end LowCellsData
end Karman.Wake

#print axioms Karman.Wake.LowCellsData.rotCore_of_records
