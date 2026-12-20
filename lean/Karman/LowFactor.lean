import Karman.LowCoreP
import Karman.FactorJoinV
import Karman.RotFactor

/-! # `lowCoreP` (k = 2 … 11) from the cell records and the two sector representations with stream part

The k = 2…11 analogue of `RotFactor.rotCore_of_records`. With Stress := `VK.Feature` and P := `VK.em` (a linear
isometry), `Freq.lowCoreP Feature k` follows from
* the lower clause from the cell records on the rows Λ = `lam1 (tbl F M) hθ (kapK k)` (`lowCore_lower_of_records_lam`);
* the two sector representations with stream part on the same rows: for every a there are v ∈ HSK k in the sector and
  T ∈ Feature with ⟪a, Λ₀ w⟫ ± ⟪a, Λ₀ (reflV w)⟫ − ⟪centreKP k v, w⟫ = ⟪T, em w⟫ for all w and
  ‖T‖² + (c₁‖v‖)² + (c₂ m(v))² ≤ U·2‖a‖², Λ₀ = `lam0 (tbl F M) hθ (kapK k)`, c₁ = fl(.2), c₂ = fl(.15). The + sign is the
  +1 sector (program parity 'o', U = `rotUpper k false`), the − sign the −1 sector ('e', `rotUpper k true`);
The sector representations are what the separation records sep-ke/o.txt certify on the true field; their discharge
from `SepCertified k par` (stream fields `SepStream`, the centre representer `SepCentreRep`, the stress fields
`SepStress`, the rows `SepRowFlat`) is the next step.
-/

noncomputable section
namespace Karman.Wake
namespace LowCellsData
open VK LowCells CellData

/-- The operator of the separation records commutes with the reflection. -/
theorem commutes_centreKP (k : ℕ) : Commutes (Freq.kapK k) (Freq.centreKP k) := by
  unfold Freq.centreKP
  exact ((commutes_gradOp _).add ((commutes_massOp _).smul _)).add
    ((commutes_baseTransportK _ _).smul _)

/-- **`lowCore_lower_of_records` with the rows named** (2 ≤ k ≤ 11): Λ = `lam1 (tbl F M) hθ (kapK k)`. -/
theorem lowCore_lower_of_records_lam {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 11) (F : CellFile k true)
    (M : MeshFile (meshSep k)) (hD : RecordFacts F M) (hC : CellCertified k F M) (hfar : FarCertified k)
    (hP : PoincHigh)
    (hθ : ∀ c, -Real.pi < LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) ∧
      LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) + LogPolar.boxB (tbl F M).bt ((tbl F M).box c) ≤ Real.pi)
    (w : Freq.HSK k) :
    ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * Freq.gK k w ^ 2 +
      0.0039 * Freq.mK k w ^ 2 ≤ (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re +
        ‖lam1 (tbl F M) hθ (Freq.kapK k) w‖ ^ 2 := by
  have h12 : k ≠ 12 := by omega
  have hsym : symP k = symK cLo etaLo lmLo k := by simp only [symP, ccP, etaP, lmP, h12, if_false]
  have hlimP : limP k = 1 - etaLo - cLo - glP := by simp only [limP, ccP, etaP, h12, if_false]
  have hη : 0 < etaLo := by unfold etaLo; norm_num
  have hlim : 0 ≤ 1 - etaLo - cLo - glP := by unfold etaLo cLo glP; norm_num
  have hT0 := OKs_of_records (cs := F.cells) (kn := M.knots) (hlimP ▸ hlim) hD hC hfar hP
  rw [hsym, hlimP] at hT0
  have hT : TableOKs (tbl F M) (symK cLo etaLo lmLo k) (1 - etaLo - cLo - glP) (rotGamma k * Freq.kapK k) :=
    hT0
  have hw := lower_of_cells_s_lam cLo etaLo glP lmLo k hη hlim (rotGamma_nonneg k) (tbl F M) hT w
  change _ ≤ _ + ‖lam1 (tbl F M) hθ (Freq.kapK k) w‖ ^ 2 at hw
  have hc : cLo = (5404319552844595/18014398509481984:ℝ) := by unfold cLo; norm_num
  have hg : (0.0099 : ℝ) ≤ glP := by unfold glP; norm_num
  have hm := lo_mass hk2 hk
  rw [hc] at hw
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (Freq.gK k w)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (Freq.mK k w))]

/-- **`lowCoreP Feature k` from the records and the two sector representations with stream part.** -/
theorem lowCoreP_of_records {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 11) (F : CellFile k true)
    (M : MeshFile (meshSep k)) (hD : RecordFacts F M) (hC : CellCertified k F M) (hfar : FarCertified k)
    (hP : PoincHigh)
    (hθ : ∀ c, -Real.pi < LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) ∧
      LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) + LogPolar.boxB (tbl F M).bt ((tbl F M).box c) ≤ Real.pi)
    (hplus : ∀ a : EuclideanSpace ℂ (Fin (nrow (tbl F M))), ∃ (v : Freq.HSK k) (T : Feature),
      reflV (Freq.kapK k) v = v ∧
      (∀ w, inner ℂ a (lam0 (tbl F M) hθ (Freq.kapK k) w) +
          inner ℂ a (lam0 (tbl F M) hθ (Freq.kapK k) (reflV (Freq.kapK k) w)) -
          inner ℂ (Freq.centreKP k v) w = inner ℂ T (em (Freq.kapK k) w)) ∧
      ‖T‖ ^ 2 + ((3602879701896397/18014398509481984:ℝ) * ‖v‖) ^ 2 +
        ((5404319552844595/36028797018963968:ℝ) * Freq.mK k v) ^ 2 ≤ rotUpper k false * (2 * ‖a‖ ^ 2))
    (hminus : ∀ b : EuclideanSpace ℂ (Fin (nrow (tbl F M))), ∃ (v : Freq.HSK k) (T : Feature),
      reflV (Freq.kapK k) v = -v ∧
      (∀ w, inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK k) w) -
          inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK k) (reflV (Freq.kapK k) w)) -
          inner ℂ (Freq.centreKP k v) w = inner ℂ T (em (Freq.kapK k) w)) ∧
      ‖T‖ ^ 2 + ((3602879701896397/18014398509481984:ℝ) * ‖v‖) ^ 2 +
        ((5404319552844595/36028797018963968:ℝ) * Freq.mK k v) ^ 2 ≤ rotUpper k true * (2 * ‖b‖ ^ 2)) :
    Freq.lowCoreP Feature k := by
  refine ⟨nrow (tbl F M) + nrow (tbl F M), lam1 (tbl F M) hθ (Freq.kapK k),
    (em (Freq.kapK k)).toContinuousLinearMap, fun v => le_of_eq ((em (Freq.kapK k)).norm_map v),
    lowCore_lower_of_records_lam hk2 hk F M hD hC hfar hP hθ, ?_⟩
  refine Parity.lowClause_of_rep _ _ _ (Freq.mK k) _ _ _ fun x => ?_
  obtain ⟨v, T, hT, hN⟩ := Parity.rep_joined_v (reflV (Freq.kapK k)) (reflV_reflV (Freq.kapK k))
    (em (Freq.kapK k)) (Freq.centreKP k) (commutes_centreKP k) (Freq.mK k)
    (fun w => ι_sq_split (Freq.kapK k) w) _ _ (lam0 (tbl F M) hθ (Freq.kapK k)) (rotUpper k false)
    (rotUpper k true) hplus hminus x
  refine ⟨v, T, fun w => hT w, ?_⟩
  rw [max_comm]; exact hN

end LowCellsData
end Karman.Wake

#print axioms Karman.Wake.LowCellsData.commutes_centreKP
#print axioms Karman.Wake.LowCellsData.lowCore_lower_of_records_lam
#print axioms Karman.Wake.LowCellsData.lowCoreP_of_records
