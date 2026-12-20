import Karman.CentreP
import Karman.CentreCells
import Karman.FactorDeflate

/-! # `BandSector.centreCoreS centreBP` from the k = 1 records and one representer premise

Brief: `../notes/lean/factorisation/centreP-brief.md`, items 4 and 5.

4. `centreCoreSP_lower_of_records_lam`: the lower conjunct of `centreCoreS centreBP` with the rows named,
   Λ = `lam1S F M hθ` = `lam1 (tbl F M) hθ (rotKappa 1)` composed with the inclusion of `odd ℛ`. On the program's
   frequency the mass reserve is l_m = `lmOne` = fl(.0075) ≥ .0074 itself: `lower_of_cells_s_lam` at k = 1 is on
   `centreK 1` (decimal 8.5561) with mass coefficient l_m + δ₁(8.5561 − ω_P), and
   Re(d₁⟪w, centreBP w⟫) = Re(d₁⟪w, centreK 1 w⟫) + δ₁(ω_P − 8.5561)‖w‖₂² cancels the correction exactly.
   `centreCoreSP_lower_of_records`: the same with Λ existential (the statement of `centreCoreS_lower_of_records` with
   `centreBP`).
5. `centreCoreSP_of_records`: the whole k = 1 statement, the X, Y, S clause from the representer premise through
   `VK.Parity.centreClause_of_rep` with P = `VK.em (rotKappa 1)` on `odd ℛ` (an isometry) and f = ⟪a, ·⟫.
-/

noncomputable section
namespace Karman.Wake
namespace CentreCells
open MeasureTheory Set Real
open VK LowCells LowCellsData CellData Sector

/-- The shedding reflection on E₁. -/
local notation "ℛ" => VK.reflV (rotKappa 1)
/-- Its involution law. -/
local notation "ℛh" => VK.reflV_reflV (rotKappa 1)

/-! ## 4. The lower conjunct on `centreBP` -/

/-- `Freq.centreKP 1` (= `centreBP`, `centreKP_one`) is `centreK 1` plus (ω_P − 8.5561)·i·𝒩. -/
lemma centreKP_one_eq : Freq.centreKP 1 = Freq.centreK 1 +
    (((omP 1 - 8.5561 * ((1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) • massOp (Freq.kapK 1) := by
  unfold Freq.centreKP Freq.centreK
  rw [Complex.ofReal_sub]
  module

/-- Re(d₁⟪w, centreKP 1 w⟫) = Re(d₁⟪w, centreK 1 w⟫) + δ₁(ω_P − 8.5561)‖w‖₂². -/
lemma re_centreKP_one (w : Freq.HSK 1) :
    (Freq.dRotK 1 * inner ℂ w (Freq.centreKP 1 w)).re =
      (Freq.dRotK 1 * inner ℂ w (Freq.centreK 1 w)).re +
        rotDelta 1 * (omP 1 - 8.5561 * ((1 : ℕ) : ℝ)) * Freq.mK 1 w ^ 2 := by
  have hN : inner ℂ w (massOp (Freq.kapK 1) w) = ((Freq.mK 1 w ^ 2 : ℝ) : ℂ) := by
    rw [VK.inner_massOp, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [centreKP_one_eq, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
    inner_smul_right, hN, mul_add, Complex.add_re]
  congr 1
  simp only [Freq.dRotK, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The angle condition on the k = 1 table (as in `LowFactor.lowCore_lower_of_records_lam`). -/
def AnglesOne (F : CellFile 1 true) (M : MeshFile (meshSep 1)) : Prop :=
  ∀ c, -Real.pi < LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) ∧
    LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) + LogPolar.boxB (tbl F M).bt ((tbl F M).box c) ≤ Real.pi

/-- **The rows of the k = 1 centre statement on the shedding sector**: `lam1 (tbl F M) hθ (rotKappa 1)` composed with
the inclusion of `odd ℛ`. -/
def lam1S (F : CellFile 1 true) (M : MeshFile (meshSep 1)) (hθ : AnglesOne F M) :
    ↥(odd ℛ) →L[ℂ] EuclideanSpace ℂ (Fin (nrow (tbl F M) + nrow (tbl F M))) :=
  (lam1 (tbl F M) hθ (rotKappa 1)).comp (odd ℛ).subtypeL

/-- **The lower clause on `Freq.HSK 1` for `Freq.centreKP 1` (= `centreBP`) from the cell records, rows named.** -/
theorem centreKP_one_lower_of_records_lam (F : CellFile 1 true) (M : MeshFile (meshSep 1)) (hD : RecordFacts F M)
    (hC : CellCertifiedOne F M) (hfar : FarCertifiedOne) (hP : PoincHigh) (hθ : AnglesOne F M)
    (w : Freq.HSK 1) :
    ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 + 0.0259 * Freq.gK 1 w ^ 2 +
      0.0074 * Freq.mK 1 w ^ 2 ≤
      (Freq.dRotK 1 * inner ℂ w (Freq.centreKP 1 w)).re +
        ‖lam1 (tbl F M) hθ (Freq.kapK 1) w‖ ^ 2 := by
  have hη : 0 < etaLo := by unfold etaLo; norm_num
  have hlim : 0 ≤ 1 - etaLo - cLo - glOne := by unfold etaLo cLo glOne; norm_num
  have hT : TableOKs (tbl F M) (symK cLo etaLo lmOne 1) (1 - etaLo - cLo - glOne)
      (rotGamma 1 * Freq.kapK 1) :=
    OKs_of_records (cs := F.cells) (kn := M.knots) hlim hD hC hfar hP
  have hw := lower_of_cells_s_lam cLo etaLo glOne lmOne 1 hη hlim (rotGamma_nonneg 1) (tbl F M) hT w
  change _ ≤ _ + ‖lam1 (tbl F M) hθ (Freq.kapK 1) w‖ ^ 2 at hw
  have hre := re_centreKP_one w
  have hc : cLo = (5404319552844595/18014398509481984:ℝ) := by unfold cLo; norm_num
  have hg : (0.0259 : ℝ) ≤ glOne := by unfold glOne; norm_num
  have hm : (0.0074 : ℝ) ≤ lmOne := by unfold lmOne; norm_num
  rw [hc] at hw
  rw [hre]
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (Freq.gK 1 w)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (Freq.mK 1 w))]

/-- **The lower conjunct of `BandSector.centreCoreS centreBP` from the k = 1 cell records, rows named**
(Λ = `lam1S F M hθ`). -/
theorem centreCoreSP_lower_of_records_lam (F : CellFile 1 true) (M : MeshFile (meshSep 1))
    (hD : RecordFacts F M) (hC : CellCertifiedOne F M) (hfar : FarCertifiedOne) (hP : PoincHigh)
    (hθ : AnglesOne F M) (w : ↥(odd ℛ)) :
    ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 +
      0.0259 * gSemi (w : VK.E₁) ^ 2 + 0.0074 * mSemi (w : VK.E₁) ^ 2 ≤
      (dRot * inner ℂ w (compressL ℛh centreBP w)).re + ‖lam1S F M hθ w‖ ^ 2 := by
  have hw := centreKP_one_lower_of_records_lam F M hD hC hfar hP hθ (w : VK.E₁)
  rw [inner_compressL]
  exact hw

/-- **The lower conjunct of `BandSector.centreCoreS centreBP` from the k = 1 cell records**: the statement of
`centreCoreS_lower_of_records` with `centreBP`. -/
theorem centreCoreSP_lower_of_records (F : CellFile 1 true) (M : MeshFile (meshSep 1)) (hD : RecordFacts F M)
    (hC : CellCertifiedOne F M) (hfar : FarCertifiedOne) (hP : PoincHigh) :
    ∃ (n : ℕ) (Λ : ↥(odd ℛ) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ∀ w : ↥(odd ℛ), ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 +
        0.0259 * gSemi (w : VK.E₁) ^ 2 + 0.0074 * mSemi (w : VK.E₁) ^ 2 ≤
        (dRot * inner ℂ w (compressL ℛh centreBP w)).re + ‖Λ w‖ ^ 2 := by
  have hlim : 0 ≤ 1 - etaLo - cLo - glOne := by unfold etaLo cLo glOne; norm_num
  have hT : TableOKs (tbl F M) (symK cLo etaLo lmOne 1) (1 - etaLo - cLo - glOne)
      (rotGamma 1 * Freq.kapK 1) :=
    OKs_of_records (cs := F.cells) (kn := M.knots) hlim hD hC hfar hP
  exact ⟨_, lam1S F M hT.angles, centreCoreSP_lower_of_records_lam F M hD hC hfar hP hT.angles⟩

/-! ## 5. The whole k = 1 statement on `centreBP` -/

/-- **`BandSector.centreCoreS centreBP` from the k = 1 records and one representer premise.** With the rows
Λ = `lam1S F M hθ`, the deflation vector `a` and, for every row vector x, a sector field v and a stress T with
⟪x, Λ w⟫ − ⟪centreBP v, w⟫ = ⟪T, em w⟫ on `odd ℛ` and ‖T‖² + (c₁‖v‖)² + (c₂‖v‖₂)² ≤ U₁‖x‖² + |⟪a, x⟫|²
(U₁ = `rotUpper 1 true`, c₁ = fl(.2), c₂ = fl(.15)): the form the k = 1 separation record certifies. -/
theorem centreCoreSP_of_records (F : CellFile 1 true) (M : MeshFile (meshSep 1)) (hD : RecordFacts F M)
    (hC : CellCertifiedOne F M) (hfar : FarCertifiedOne) (hP : PoincHigh) (hθ : AnglesOne F M)
    (a : EuclideanSpace ℂ (Fin (nrow (tbl F M) + nrow (tbl F M))))
    (hrep : ∀ x : EuclideanSpace ℂ (Fin (nrow (tbl F M) + nrow (tbl F M))), ∃ (v : ↥(odd ℛ)) (T : VK.Feature),
      (∀ w : ↥(odd ℛ), inner ℂ x (lam1S F M hθ w) - inner ℂ (compressL ℛh centreBP v) w =
        inner ℂ T (VK.em (rotKappa 1) w)) ∧
      ‖T‖ ^ 2 + ((3602879701896397/18014398509481984:ℝ) * ‖v‖) ^ 2 +
        ((5404319552844595/36028797018963968:ℝ) * mSemi (v : VK.E₁)) ^ 2 ≤
        rotUpper 1 true * ‖x‖ ^ 2 + ‖inner ℂ a x‖ ^ 2) :
    BandSector.centreCoreS (St := VK.Feature) centreBP := by
  refine ⟨_, lam1S F M hθ, innerSL ℂ a,
    (VK.em (rotKappa 1)).toContinuousLinearMap.comp (odd ℛ).subtypeL,
    fun v => le_of_eq ((VK.em (rotKappa 1)).norm_map (v : VK.E₁)),
    centreCoreSP_lower_of_records_lam F M hD hC hfar hP hθ, ?_⟩
  exact VK.Parity.centreClause_of_rep (lam1S F M hθ) (compressL ℛh centreBP)
    ((VK.em (rotKappa 1)).toContinuousLinearMap.comp (odd ℛ).subtypeL) (fun v => mSemi (v : VK.E₁))
    (3602879701896397/18014398509481984:ℝ) (5404319552844595/36028797018963968:ℝ) (rotUpper 1 true) a hrep

end CentreCells
end Karman.Wake

#print axioms Karman.Wake.CentreCells.re_centreKP_one
#print axioms Karman.Wake.CentreCells.centreCoreSP_lower_of_records_lam
#print axioms Karman.Wake.CentreCells.centreCoreSP_lower_of_records
#print axioms Karman.Wake.CentreCells.centreCoreSP_of_records
