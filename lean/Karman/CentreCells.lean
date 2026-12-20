import Karman.LowCellsData
import Karman.BandSector
import Karman.CentreSplit

/-! # The lower clause of `BandSector.centreCoreS centreB` from the k = 1 cell records

The analogue at k = 1 of `LowCellsData.lowCore_lower_of_records`. Log: `../notes/lean/low-cells/log.md` (heading
"CentreCells").

The k = 1 program constants (`cells.py:parameters(1)` at karman 26d4411, `rigour/certificates/oscillation/proof/`):
η = .35, c = .3 (as for 2 ≤ k ≤ 11: `etaLo`, `cLo`), gl = .026, l_m = .0075, here as the exact doubles `glOne`, `lmOne`.
The rates: `de = fem.rates(om, lam, eta, 1.)[0]` (θ-factor 1) and `kap = fem.rates(om, lam, eta, .5)[1]`; these are
exactly the doubles `rotDelta 1 = 3135252502773943/2^58` and `rotKappa 1 = 5029787613559525/2^57` (exact Python
`Fraction` check of the program's float expressions with LC = 23.465, FREQ = 8.5561). The records are
`data/cells/cells-1e.txt` (`CellFile 1 true`) on the knots `data/cells/mesh-sep1.txt` (`MeshFile (meshSep 1)`).

1. The k = 1 premises: `CellCertifiedOne` (every record satisfies `RecCertified` for the k = 1 symbol, budget and
   charge), `FarCertifiedOne`.
2. `centreK_lower_of_records`: the lower form for `Freq.centreK 1` on all of `Freq.HSK 1`, reserves .0259, .0074
   (`lower_of_cells_s` at k = 1; the mass reserve absorbs δ₁(8.5561 − ω_P), ω_P = fl(8.5561)).
3. `centreK_one`: `Freq.centreK 1 = centreB` on `VK.E₁` (`Freq.HSK 1` and `VK.E₁` are the same type: `kapK 1` reduces
   to `rotKappa 1`).
4. `centreCoreS_lower_of_records`: the lower conjunct of `BandSector.centreCoreS centreB`, verbatim.
5. Guards: the k = 1 data facts on the pinned files (compiled `#guard` on `include_str`, digest-checked).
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

/-! ## 1. The k = 1 premises -/

/-- gl = fl(.026). -/
def glOne : ℝ := (7493989779944505 / 288230376151711744 : ℚ)
/-- l_m = fl(.0075). -/
def lmOne : ℝ := (1080863910568919 / 144115188075855872 : ℚ)
/-- The cell symbol of harmonic 1: `symK` with c = fl(.3), η = fl(.35), l_m = fl(.0075). -/
def symOne : Point → Matrix Idx Idx ℝ := symK cLo etaLo lmOne 1
/-- lim = 1 − η − c − gl. -/
def limOne : ℝ := 1 - etaLo - cLo - glOne
/-- The mass charge γ₁ κ₁. -/
def gamOne : ℝ := rotGamma 1 * Freq.kapK 1

/-- **The cell (b) premise** of harmonic 1: every record of `cells-1e.txt` satisfies `RecCertified` for `symOne`,
budget `limOne` and charge `gamOne` on the sep1 knots. -/
def CellCertifiedOne (F : CellFile 1 true) (M : MeshFile (meshSep 1)) : Prop :=
  ∀ c ∈ F.cells, RecCertified symOne limOne gamOne M.bx M.theta c

/-- **The far premise** at k = 1: N₁(x) ≤ 0 (real quadratic form) for |x| ≥ 17000. -/
def FarCertifiedOne : Prop :=
  ∀ x : Point, 17000 ≤ radius x → ∀ z : Idx → ℝ, LogPolar.rqf (symOne x) z ≤ 0

/-! ## 2. The lower form on all of `HSK 1` -/

lemma one_mass : (0.0074 : ℝ) ≤ lmOne + rotDelta 1 * (8.5561 * ((1 : ℕ) : ℝ) - omP 1) := by
  unfold lmOne omP freqP
  norm_num [rotDelta]

/-- **The lower clause of the k = 1 centre statement on `HSK 1` from the cell records.** -/
theorem centreK_lower_of_records (F : CellFile 1 true) (M : MeshFile (meshSep 1)) (hD : RecordFacts F M)
    (hC : CellCertifiedOne F M) (hfar : FarCertifiedOne) (hP : PoincHigh) :
    ∃ (n : ℕ) (Λ : Freq.HSK 1 →L[ℂ] EuclideanSpace ℂ (Fin n)), ∀ w,
      ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 + 0.0259 * Freq.gK 1 w ^ 2 +
        0.0074 * Freq.mK 1 w ^ 2 ≤ (Freq.dRotK 1 * inner ℂ w (Freq.centreK 1 w)).re + ‖Λ w‖ ^ 2 := by
  have hη : 0 < etaLo := by unfold etaLo; norm_num
  have hlim : 0 ≤ 1 - etaLo - cLo - glOne := by unfold etaLo cLo glOne; norm_num
  have hT : TableOKs (tbl F M) (symK cLo etaLo lmOne 1) (1 - etaLo - cLo - glOne)
      (rotGamma 1 * Freq.kapK 1) :=
    OKs_of_records (cs := F.cells) (kn := M.knots) hlim hD hC hfar hP
  obtain ⟨n, Λ, h⟩ := lower_of_cells_s cLo etaLo glOne lmOne 1 hη hlim (rotGamma_nonneg 1) (tbl F M) hT
  refine ⟨n, Λ, fun w => ?_⟩
  have hw := h w
  have hc : cLo = (5404319552844595/18014398509481984:ℝ) := by unfold cLo; norm_num
  have hg : (0.0259 : ℝ) ≤ glOne := by unfold glOne; norm_num
  have hm := one_mass
  rw [hc] at hw
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (Freq.gK 1 w)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (Freq.mK 1 w))]

/-! ## 3. `centreK 1` is `centreB` -/

lemma kapK_one : Freq.kapK 1 = rotKappa 1 := Freq.kapK_eq le_rfl (by norm_num)

lemma freq_one_cast : (((8.5561 * ((1 : ℕ) : ℝ) : ℝ)) : ℂ) = (8.5561 : ℂ) := by
  have e1 : (8.5561 : ℝ) = 85561 / 10000 := by norm_num
  have e2 : (8.5561 : ℂ) = 85561 / 10000 := by norm_num
  rw [Nat.cast_one, mul_one, e1, e2, Complex.ofReal_div]
  norm_num

/-- **`Freq.centreK 1 = centreB`** (on `Freq.HSK 1 = VK.E₁`). -/
theorem centreK_one : (Freq.centreK 1 : VK.E₁ →L[ℂ] VK.E₁) = centreB := by
  unfold Freq.centreK centreB
  rw [freq_one_cast]
  rfl

/-! ## 4. The lower conjunct of `centreCoreS centreB` -/

/-- **The lower clause of `BandSector.centreCoreS centreB` from the k = 1 cell records**: under the data facts of
`cells-1e.txt` on `mesh-sep1.txt` (checked by the guards below), the (b) premise of every record, the far premise and
the Poincaré constants of degrees 2 … 7 (BLOCKED), there is a continuous linear Λ on the shedding sector with the
lower form of `centreCoreS` (reserves .0259, .0074). -/
theorem centreCoreS_lower_of_records (F : CellFile 1 true) (M : MeshFile (meshSep 1)) (hD : RecordFacts F M)
    (hC : CellCertifiedOne F M) (hfar : FarCertifiedOne) (hP : PoincHigh) :
    ∃ (n : ℕ) (Λ : ↥(odd ℛ) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ∀ w : ↥(odd ℛ), ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 +
        0.0259 * gSemi (w : VK.E₁) ^ 2 + 0.0074 * mSemi (w : VK.E₁) ^ 2 ≤
        (dRot * inner ℂ w (compressL ℛh centreB w)).re + ‖Λ w‖ ^ 2 := by
  obtain ⟨n, Λ, h⟩ := centreK_lower_of_records F M hD hC hfar hP
  refine ⟨n, (Λ : VK.E₁ →L[ℂ] EuclideanSpace ℂ (Fin n)).comp (odd ℛ).subtypeL, fun w => ?_⟩
  have hw := h (w : VK.E₁)
  have e : centreB (w : VK.E₁) = (Freq.centreK 1 : VK.E₁ →L[ℂ] VK.E₁) (w : VK.E₁) :=
    (congrArg (fun T : VK.E₁ →L[ℂ] VK.E₁ => T (w : VK.E₁)) centreK_one).symm
  rw [inner_compressL, e]
  exact hw

/-! ## 5. Guards: the k = 1 data facts on the pinned files (compiled evaluation through `include_str`; no theorem
depends on these strings) -/

private def mesh1 : String := include_str "../../data/cells/mesh-sep1.txt"
private def recs1 : String := include_str "../../data/cells/cells-1e.txt"

-- The guarded strings are the pinned files.
#guard Sha256.hex mesh1.toUTF8 = meshDigest 1
#guard Sha256.hex recs1.toUTF8 = cellDigest 1 true
-- `RecordFacts F M` for k = 1 (`F.cells = (parseCells F.1).getD []`, `M.knots = (parseMesh M.1).getD ([], [])`).
#guard recordFactsB ((parseCells recs1).getD []) ((parseMesh mesh1).getD ([], []))
-- Controls, guarded negated: the records without their first cell, and a mesh-end bound past the last knot.
#guard !recordFactsB (((parseCells recs1).getD []).tail) ((parseMesh mesh1).getD ([], []))
#guard !(decide ((98388 / 10000 : ℚ) ≤ ((parseMesh mesh1).getD ([], [])).1.getD 464 0))

lemma meshSep_one : meshSep 1 = 1 := by unfold meshSep; rw [if_pos rfl]

end CentreCells
end Karman.Wake

#print axioms Karman.Wake.CentreCells.centreK_lower_of_records
#print axioms Karman.Wake.CentreCells.centreK_one
#print axioms Karman.Wake.CentreCells.centreCoreS_lower_of_records
