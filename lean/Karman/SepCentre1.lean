import Karman.SepLow
import Karman.CentrePRec

/-! # `BandSector.centreCoreS centreBP` from the k = 1 separation record

The k = 1 analogue of `SepLow.lowCoreP_of_sep`, on the shedding sector `odd ℛ` (ℛ = `reflV (rotKappa 1)`).
The (b) premise `SepCertified1 F M` is the conclusion of the k = 1 record sep-1e.txt (parity 'e' only;
`separation.py:upper` with q = 1, the deflation vector `d` of `finish`; `notes/lean/factorisation-spec.md` §6,
`FactorDeflate.lean`): for the record's mesh there is `d` such that for every row vector `b` there are stream and
stress coefficients with the program's boundary conditions and
`∫_{upper} |centreFlat κ₁ ω_P Ψ + hqPk κ₁ (ext cσ) (ext cτ) + rowFlat b|² + ∫_{upper} |V|² ≤ U₁‖b‖² + |⟪d, b⟫|²`,
κ₁ = `rotKappa 1`, ω_P = `omP 1`, U₁ = `rotUpper 1 true`.

Reduction to the 2·nrow rows of `lam1S`: for x = (x₁, x₂) take b = −2^{-1/2}(x₁ − x₂). On `odd ℛ`,
⟪x, lam1S w⟫ = ⟪x₁ − x₂, Λ₀ w⟫, the row feature of b gives −2^{-1/2}·2⟪b, Λ₀ w⟫ = ⟪x₁ − x₂, Λ₀ w⟫,
‖b‖² = ½‖x₁ − x₂‖² ≤ ‖x‖², and ⟪d, b⟫ = ⟪a', x⟫ with a' = (−2^{-1/2} d, 2^{-1/2} d).
v = −(stream field of Ψ) lies in `odd ℛ` (even stream), T = flatFeature Φ.

Control: `controls/SepCentre1Fail.lean`.
-/

noncomputable section
namespace Karman.Wake
namespace CentreCells
open MeasureTheory Set
open scoped ComplexConjugate
open VK LowCells LowCellsData CellData Sector Stress

/-- The shedding reflection on E₁. -/
local notation "ℛ" => VK.reflV (rotKappa 1)
/-- Its involution law. -/
local notation "ℛh" => VK.reflV_reflV (rotKappa 1)

/-! ## 1. The premise -/

/-- **The k = 1 separation record** (sep-1e.txt; separation.py with element.cpp, joint.cpp at karman 26d4411,
`upper` with q = 1), as its conclusion on the true field: for every mesh structure with the record's knots there is a
deflation vector d (chosen before the row vector) such that for every row vector b there are stream coefficients
c₀, cs and stress coefficients cσ, cτ with the program's boundary conditions (parity 'e') and
∫|Φ|² + ∫|V|² ≤ U₁‖b‖² + |⟪d, b⟫|². -/
def SepCertified1 (F : CellFile 1 true) (M : MeshFile (meshSep 1)) : Prop :=
  ∀ Ms : SepStress.Mesh, Ms.t₁ = (tbl F M).bx → Ms.n₁ = (tbl F M).nx → Ms.t₂ = (tbl F M).bt →
    Ms.n₂ = (tbl F M).nt →
  ∃ d : EuclideanSpace ℂ (Fin (nrow (tbl F M))),
  ∀ b : EuclideanSpace ℂ (Fin (nrow (tbl F M))), ∃ (c₀ : ℂ) (cs cσ cτ : ℕ → ℕ → ℂ),
    SepStream.SepBC Ms true c₀ cs ∧ SepStress.OuterBC Ms cσ ∧ SepStress.OuterBC Ms cτ ∧
    SepStress.AxisBC Ms cτ ∧
    (∫ q in upperQ, ∑ s : Fin 3, ‖(SepRep.centreFlat (rotKappa 1) (LowCells.omP 1) (SepStream.sepPsi Ms true c₀ cs) +
        hqPk (rotKappa 1) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ) + rowFlat (tbl F M) (rotKappa 1) b) s q.1 q.2‖ ^ 2) +
    (∫ q in upperQ, ∑ s : Fin 3, ‖vFlat (rotKappa 1) (SepStream.sepPsi Ms true c₀ cs) s q.1 q.2‖ ^ 2) ≤
      rotUpper 1 true * ‖b‖ ^ 2 + ‖inner ℂ d b‖ ^ 2

/-! ## 2. Scalars and the row reduction -/

lemma c2_mul_c2 : (2 : ℂ) * (c2 * c2) = 1 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hcs : c2 * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := c2_mul_sqrt
  linear_combination (c2 * ((Real.sqrt 2 : ℝ) : ℂ) + 1) * hcs - c2 ^ 2 * hs2

lemma norm_c2_sq : ‖c2‖ ^ 2 = 1 / 2 := by
  rw [c2, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- ‖−2^{-1/2}(x₁ − x₂)‖² ≤ ‖x₁‖² + ‖x₂‖². -/
lemma norm_red_sq_le {n : ℕ} (x₁ x₂ : EuclideanSpace ℂ (Fin n)) :
    ‖-(c2 • (x₁ - x₂))‖ ^ 2 ≤ ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [norm_neg, norm_smul, mul_pow, norm_c2_sq]
  have h := norm_sub_le x₁ x₂
  have h0 := norm_nonneg (x₁ - x₂)
  nlinarith [sq_nonneg (‖x₁‖ - ‖x₂‖), norm_nonneg x₁, norm_nonneg x₂]

/-- ⟪d, −2^{-1/2}(x₁ − x₂)⟫ = ⟪(−2^{-1/2} d, 2^{-1/2} d), (x₁, x₂)⟫. -/
lemma inner_red {n : ℕ} (d x₁ x₂ : EuclideanSpace ℂ (Fin n)) :
    inner ℂ d (-(c2 • (x₁ - x₂))) =
      inner ℂ (Parity.appendL n n (-(c2 • d), c2 • d)) (Parity.appendL n n (x₁, x₂)) := by
  rw [Parity.inner_appendL]
  simp only [inner_neg_right, inner_smul_right, inner_sub_right, inner_neg_left, inner_smul_left, conj_c2]
  ring

/-! ## 3. `centreCoreS centreBP` -/

/-- **`BandSector.centreCoreS centreBP` from the k = 1 records**: the k = 1 cell records, the row fact and the
separation record `SepCertified1 F M` give `BandSector.centreCoreS (St := VK.Feature) centreBP`. -/
theorem centreCoreSP_of_sep (F : CellFile 1 true) (M : MeshFile (meshSep 1)) (hD : RecordFacts F M)
    (hR : RowFacts F) (hC : CellCertifiedOne F M) (hfar : FarCertifiedOne) (hP : PoincHigh)
    (hSe : SepCertified1 F M) : BandSector.centreCoreS (St := VK.Feature) centreBP := by
  have hlim : 0 ≤ 1 - etaLo - cLo - glOne := by unfold etaLo cLo glOne; norm_num
  have hT : TableOKs (tbl F M) (symK cLo etaLo lmOne 1) (1 - etaLo - cLo - glOne)
      (rotGamma 1 * Freq.kapK 1) :=
    OKs_of_records (cs := F.cells) (kn := M.knots) hlim hD hC hfar hP
  have hθ : AnglesOne F M := hT.angles
  have hup := hup_of_OKs hT
  have hrow := nrow_pos_of_rowFacts F M hR
  set Ms := meshOfOKs hT hrow with hMs
  obtain ⟨d, hd⟩ := hSe Ms rfl rfl rfl rfl
  have hU : 0 ≤ rotUpper 1 true := by norm_num [rotUpper]
  refine centreCoreSP_of_records F M hD hC hfar hP hθ
    (Parity.appendL _ _ (-(c2 • d), c2 • d)) (fun x => ?_)
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := Parity.exists_append x
  obtain ⟨c₀, cs, cσ, cτ, hbc, hσ, hτ, hax, hint⟩ := hd (-(c2 • (x₁ - x₂)))
  have h := SepStream.sepPsi_streamHyp Ms hbc
  have he := SepStream.sepPsi_even Ms c₀ cs
  set Φ : Flat := SepRep.centreFlat (rotKappa 1) (LowCells.omP 1) (SepStream.sepPsi Ms true c₀ cs) +
    hqPk (rotKappa 1) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ) +
    rowFlat (tbl F M) (rotKappa 1) (-(c2 • (x₁ - x₂))) with hΦ
  have hc2 := fl2_centreFlat h (rotKappa 1) (LowCells.omP 1) he
  have hq2 := SepStress.fl2_even Ms (rotKappa 1) hσ hτ
  have hr2 := fl2_rowFlat (tbl F M) (rotKappa 1) hθ hup (-(c2 • (x₁ - x₂)))
  have hodd : -toVκ (rotKappa 1) (streamField (SepStream.sepPsi Ms true c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (rotKappa 1))
      ∈ odd ℛ := by
    show ℛ (-_) = -(-_)
    rw [map_neg, reflV_streamField_even h he (rotKappa 1)]
  refine ⟨⟨_, hodd⟩, flatFeature Φ, fun w => ?_, ?_⟩
  · have hw : ℛ (w : VK.E₁) = -(w : VK.E₁) := w.2
    have h0 : inner ℂ (flatFeature (hqPk (rotKappa 1) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ)))
        (em (rotKappa 1) (w : VK.E₁)) = 0 := by
      rw [← inner_conj_symm, SepStress.sep_orth_even Ms (rotKappa 1) hσ hτ hax (w : VK.E₁), map_zero]
    have hcen : inner ℂ (flatFeature (SepRep.centreFlat (rotKappa 1) (LowCells.omP 1)
        (SepStream.sepPsi Ms true c₀ cs))) (em (rotKappa 1) (w : VK.E₁)) =
        inner ℂ (centreBP (toVκ (rotKappa 1)
          (streamField (SepStream.sepPsi Ms true c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (rotKappa 1)))) (w : VK.E₁) := by
      rw [← inner_conj_symm, SepRep.centreFlat_rep_even (rotKappa 1) (LowCells.omP 1) h he (w : VK.E₁),
        inner_conj_symm]
      rfl
    have hB : inner ℂ (compressL ℛh centreBP ⟨_, hodd⟩) w =
        -inner ℂ (centreBP (toVκ (rotKappa 1)
          (streamField (SepStream.sepPsi Ms true c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (rotKappa 1)))) (w : VK.E₁) := by
      rw [← inner_conj_symm, inner_compressL, inner_conj_symm]
      show inner ℂ (centreBP (-_)) (w : VK.E₁) = _
      rw [map_neg, inner_neg_left]
    have hL : inner ℂ (Parity.appendL _ _ (x₁, x₂)) (lam1S F M hθ w) =
        inner ℂ x₁ (lam0 (tbl F M) hθ (rotKappa 1) (w : VK.E₁)) -
          inner ℂ x₂ (lam0 (tbl F M) hθ (rotKappa 1) (w : VK.E₁)) := by
      show inner ℂ _ (lam1 (tbl F M) hθ (rotKappa 1) (w : VK.E₁)) = _
      rw [lam1_apply, Parity.inner_appendL, hw, map_neg, inner_neg_right, sub_eq_add_neg]
    rw [hL, hB, hΦ, flatFeature_add3 hc2 hq2 hr2, inner_add_left, inner_add_left, hcen, h0, add_zero,
      flatFeature_rowFlat (tbl F M) (rotKappa 1) hθ hup, inner_smul_left, ← inner_rowRep, lam1_apply,
      Parity.inner_appendL, hw, map_neg]
    simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_sub_left, map_neg, conj_c2, neg_neg]
    linear_combination (inner ℂ x₂ (lam0 (tbl F M) hθ (rotKappa 1) (w : VK.E₁)) -
      inner ℂ x₁ (lam0 (tbl F M) hθ (rotKappa 1) (w : VK.E₁))) * c2_mul_c2
  · have hV := SepV.vterm_even (toVκ (rotKappa 1)
      (streamField (SepStream.sepPsi Ms true c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (rotKappa 1)))
      (fl2_streamFlat_even h (rotKappa 1) he) (SepStream.sep_em_even Ms hbc (rotKappa 1))
      (3602879701896397/18014398509481984 : ℝ) (5404319552844595/36028797018963968 : ℝ)
    rw [← vFlat_eq_scaleS] at hV
    rw [hV, inner_red] at hint
    have hn := norm_red_sq_le x₁ x₂
    have hx : ‖Parity.appendL _ _ (x₁, x₂)‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := Parity.norm_appendL_sq _
    have hv : ‖(⟨_, hodd⟩ : ↥(odd ℛ))‖ = ‖toVκ (rotKappa 1)
        (streamField (SepStream.sepPsi Ms true c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (rotKappa 1))‖ := by
      rw [Submodule.coe_norm, Submodule.coe_mk, norm_neg]
    have hm : mSemi ((⟨_, hodd⟩ : ↥(odd ℛ)) : VK.E₁) = ‖ι (rotKappa 1) (toVκ (rotKappa 1)
        (streamField (SepStream.sepPsi Ms true c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (rotKappa 1)))‖ := by
      show ‖VK.ι (rotKappa 1) (-_)‖ = _
      rw [map_neg, norm_neg]
    rw [norm_flatFeature_half Φ ((hc2.add hq2).add hr2), hv, hm, mul_pow, mul_pow, hx]
    nlinarith [mul_le_mul_of_nonneg_left hn hU]

/-! ## 4. Guard: `RowFacts F` for the pinned k = 1 file (compiled evaluation; no theorem depends on it) -/

private def recsOne : String := include_str "../../data/cells/cells-1e.txt"

#guard Sha256.hex recsOne.toUTF8 == cellDigest 1 true
#guard rowsB ((parseCells recsOne).getD [])
-- Control, guarded negated: the records with their row-carrying cells removed.
#guard !rowsB (((parseCells recsOne).getD []).filter fun c => c.r = 0)

end CentreCells
end Karman.Wake

#print axioms Karman.Wake.CentreCells.centreCoreSP_of_sep
#print axioms Karman.Wake.CentreCells.inner_red
#print axioms Karman.Wake.CentreCells.norm_red_sq_le
