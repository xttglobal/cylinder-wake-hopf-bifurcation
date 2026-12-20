import Karman.BlocksSector
import Karman.SepCentre1
import Karman.FactorDeflate

/-! # The centre clause of `blocks` (k = 1, +1 sector) from the k = 1 'o' separation record

The binder `blocks` of `cylinder_wake_sector` (BlocksSector.lean) asks, for each l ∈ J and |t| < .068, for the
+1-sector operator Q of the projected equation (through `spectral_lift`'s data) and a clause of the shape of `band`:
a centre operator B on `plus1` with Q close to B, a lower form for Q and the factorisation clause for B with the
upper constant `rotUpper 1 false` (program 'o'). Here:

1. `plusRep_of_sep`: the + sector representer of `lowCoreP_of_sep` (SepLow.lean) for any k, from a `TableOKs` of
   the record's table and `SepCertifiedK k F M false` (the 'o' record; no deflation vector).
2. `compressP`: compression to `plus1` (x ↦ (x + ℛx)/2 after the operator); `inner_compressP`.
3. `centreCoreP B`: the k = 1 centre statement on `plus1` (reserves .0259, .0074 as in `centreCoreS`; no
   deflation). `centreCoreP_of_sep`: it holds for `centreBP` from the k = 1 cell records and the 'o' record
   (sep-1o.txt, `SepCertifiedK 1 F M false`), with the rows `lam1` restricted to `plus1`.
4. `blocksCoreP_op`: `centreSplit A B` and `centreCoreP B` give the clause for Q = `compressP (A.op t)`.
5. `data_smul`: `spectral_lift`'s data is invariant under Q ↦ c • Q (R ↦ c • R).
6. `blocks_of_records`: the binder `blocks` of `_rem21` from `blocksD` (the same binder with Q the +1 compression
   of K + zN + lW, the operator of the −1 conjunct, and without the centre clause), the steady field, the base
   change certificate and `centreCoreP centreBP`. Q = (λ_c/l)·(K + zN + lW) = `compressP ((trialPencil TA W l).op t)`.

Control: `controls/BlocksCentreFail.lean`.
-/

noncomputable section
namespace Karman.Wake

/-! ## 1. The + sector representer from the 'o' record (any k) -/

namespace LowCellsData
open MeasureTheory Set Filter
open scoped ComplexConjugate
open VK LowCells CellData Stress

/-- **The + sector representer from the 'o' separation record**: the premise `hplus` of `lowCoreP_of_records`,
for any k, the rows `lam0` of the table taken with the angle condition of a `TableOKs`. The body is the + sector
part of `lowCoreP_of_sep`. -/
theorem plusRep_of_sep {k : ℕ} (F : CellFile k true) (M : MeshFile (meshSep k))
    {N : Point → Matrix Idx Idx ℝ} {lim Γ : ℝ} (hT : TableOKs (tbl F M) N lim Γ) (hR : RowFacts F)
    (hSo : SepCertifiedK k F M false) :
    ∀ b : EuclideanSpace ℂ (Fin (nrow (tbl F M))), ∃ (v : Freq.HSK k) (T : Feature),
      reflV (Freq.kapK k) v = v ∧
      (∀ w, inner ℂ b (lam0 (tbl F M) hT.angles (Freq.kapK k) w) +
          inner ℂ b (lam0 (tbl F M) hT.angles (Freq.kapK k) (reflV (Freq.kapK k) w)) -
          inner ℂ (Freq.centreKP k v) w = inner ℂ T (em (Freq.kapK k) w)) ∧
      ‖T‖ ^ 2 + ((3602879701896397/18014398509481984:ℝ) * ‖v‖) ^ 2 +
        ((5404319552844595/36028797018963968:ℝ) * Freq.mK k v) ^ 2 ≤ rotUpper k false * (2 * ‖b‖ ^ 2) := by
  have hθ := hT.angles
  have hup := hup_of_OKs hT
  have hrow := nrow_pos_of_rowFacts F M hR
  set Ms := meshOfOKs hT hrow with hMs
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hs
  have hcs : c2 * s = 1 := c2_mul_sqrt
  have hconj : conj s = s := Complex.conj_ofReal _
  have hK : ∀ v : Freq.HSK k, Freq.centreKP k v = (VK.gradOp (Freq.kapK k) +
      (((LowCells.omP k : ℝ) : ℂ) * Complex.I) • VK.massOp (Freq.kapK k) +
      (LC : ℂ) • Freq.baseTransportK (Freq.kapK k) LC) v := fun v => rfl
  intro b
  obtain ⟨c₀, cs, cσ, cτ, hbc, hσ, hτ, hax, hint⟩ := hSo Ms rfl rfl rfl rfl (-(s • b))
  have hax' : SepStress.AxisBC Ms cσ := by simpa using hax
  have hc0 : c₀ = 0 := hbc.wall.2.2 rfl
  have h := SepStream.sepPsi_streamHyp Ms hbc
  have ho := SepStream.sepPsi_odd Ms hbc
  set Φ : Flat := SepRep.centreFlat (Freq.kapK k) (LowCells.omP k) (SepStream.sepPsi Ms false c₀ cs) +
    hqPk (Freq.kapK k) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ) + rowFlat (tbl F M) (Freq.kapK k) (-(s • b))
    with hΦ
  have hc2 := fl2Full_oddExt_centreFlat h (Freq.kapK k) (LowCells.omP k) ho
  have hq2 := SepStress.fl2_odd Ms (Freq.kapK k) hσ hτ
  have hr2 := fl2Full_rowFlat_odd (tbl F M) (Freq.kapK k) hθ hup (-(s • b))
  refine ⟨-toVκ (Freq.kapK k) (streamField (SepStream.sepPsi Ms false c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (Freq.kapK k)),
    flatFeatureO Φ, ?_, fun w => ?_, ?_⟩
  · rw [map_neg, reflV_streamField_odd h ho hc0 (Freq.kapK k)]
  · have h0 : inner ℂ (flatFeatureO (hqPk (Freq.kapK k) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ)))
        (em (Freq.kapK k) w) = 0 := by
      rw [← inner_conj_symm, SepStress.sep_orth_odd Ms (Freq.kapK k) hσ hτ hax' w, map_zero]
    have hcen : inner ℂ (flatFeatureO (SepRep.centreFlat (Freq.kapK k) (LowCells.omP k)
        (SepStream.sepPsi Ms false c₀ cs))) (em (Freq.kapK k) w) =
        inner ℂ (Freq.centreKP k (toVκ (Freq.kapK k)
          (streamField (SepStream.sepPsi Ms false c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (Freq.kapK k)))) w := by
      rw [← inner_conj_symm, SepRep.centreFlat_rep_odd (Freq.kapK k) (LowCells.omP k) h ho w,
        inner_conj_symm, hK]
    rw [hΦ, flatFeatureO_add3 hc2 hq2 hr2, inner_add_left, inner_add_left, hcen, h0, add_zero,
      flatFeatureO_rowFlat (tbl F M) (Freq.kapK k) hθ hup, inner_smul_left, ← inner_rowRep, lam1_apply,
      Parity.inner_appendL]
    simp only [map_neg, inner_neg_left, inner_smul_left, conj_c2, hconj]
    linear_combination (-(inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK k) w)) -
      inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK k) (reflV (Freq.kapK k) w))) * hcs
  · have hΦ2 : FL2Full (flatOddExt Φ) := fl2Full_oddExt_add (fl2Full_oddExt_add hc2 hq2) hr2
    have hV := SepV.vterm_odd (toVκ (Freq.kapK k)
      (streamField (SepStream.sepPsi Ms false c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (Freq.kapK k)))
      (fl2Full_streamFlat_odd h (Freq.kapK k) ho) (SepStream.sep_em_odd Ms hbc (Freq.kapK k))
      (3602879701896397/18014398509481984 : ℝ) (5404319552844595/36028797018963968 : ℝ)
    rw [← vFlat_eq_scaleS] at hV
    have hb2 := norm_sqrt_smul_sq b
    rw [← hs] at hb2
    rw [hb2, hV] at hint
    rw [norm_flatFeatureO_half Φ hΦ2, norm_neg, Freq.mK, map_neg, norm_neg, mul_pow, mul_pow]
    linarith

end LowCellsData

namespace BlocksCentre
open Set Filter Metric MeasureTheory
open scoped Topology InnerProduct ComplexConjugate
open Sector BlocksSector LowCellsData CellData LowCells

/-- The reflection on `HSK 1`. -/
local notation "R⁺" => VK.reflV (Freq.kapK 1)

lemma hRp : ∀ x, R⁺ (R⁺ x) = x := VK.reflV_reflV _

/-! ## 2. Compression to `plus1` -/

/-- The even part (x + ℛx)/2. -/
def pe (x : Freq.HSK 1) : Freq.HSK 1 := (2⁻¹ : ℂ) • (x + R⁺ x)

lemma pe_mem (x : Freq.HSK 1) : pe x ∈ plus1 := by
  rw [mem_plus1, pe, map_smul, map_add, hRp, add_comm]

lemma inner_R_plus {u : Freq.HSK 1} (hu : R⁺ u = u) (x : Freq.HSK 1) :
    inner ℂ u (R⁺ x) = inner ℂ u x := by
  conv_lhs => rw [← hu]
  exact LinearIsometryEquiv.inner_map_map _ _ _

lemma inner_pe {u : Freq.HSK 1} (hu : R⁺ u = u) (x : Freq.HSK 1) : inner ℂ u (pe x) = inner ℂ u x := by
  rw [pe, inner_smul_right, inner_add_right, inner_R_plus hu]
  ring

/-- The even part, as a map into `plus1`. -/
def projP : Freq.HSK 1 →L[ℂ] plus1 :=
  ((2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ (Freq.HSK 1) +
    ((R⁺).toContinuousLinearEquiv : Freq.HSK 1 →L[ℂ] Freq.HSK 1))).codRestrict plus1 (fun x => pe_mem x)

/-- Compression to `plus1`. -/
def compressP : (Freq.HSK 1 →L[ℂ] Freq.HSK 1) →L[ℂ] (plus1 →L[ℂ] plus1) :=
  (ContinuousLinearMap.compL ℂ plus1 (Freq.HSK 1) plus1 projP).comp
    ((ContinuousLinearMap.compL ℂ plus1 (Freq.HSK 1) (Freq.HSK 1)).flip plus1.subtypeL)

theorem coe_compressP (T : Freq.HSK 1 →L[ℂ] Freq.HSK 1) (x : plus1) :
    ((compressP T x : plus1) : Freq.HSK 1) = pe (T x) := rfl

theorem inner_compressP (T : Freq.HSK 1 →L[ℂ] Freq.HSK 1) (x y : plus1) :
    inner ℂ y (compressP T x) = inner ℂ (y : Freq.HSK 1) (T x) := by
  rw [Submodule.coe_inner, coe_compressP, inner_pe (mem_plus1.1 y.2)]

lemma compressP_add3 (B R₁ R₂ : Freq.HSK 1 →L[ℂ] Freq.HSK 1) :
    compressP (B + R₁ + R₂) = compressP B + compressP R₁ + compressP R₂ := by
  rw [map_add, map_add]

lemma compressP_comb (a b c : ℂ) (K N W : Freq.HSK 1 →L[ℂ] Freq.HSK 1) :
    compressP (a • K + b • N + c • W) = a • compressP K + b • compressP N + c • compressP W := by
  rw [map_add, map_add, map_smul, map_smul, map_smul]

/-! ## 3. The centre statement on `plus1` -/

/-- **The k = 1 centre statement on the +1 sector** (program 'o'): `centreCoreS` with the space `plus1`, the
operator `compressP B`, and the factorisation clause with `rotUpper 1 false` and no deflation. -/
def centreCoreP (B : Freq.HSK 1 →L[ℂ] Freq.HSK 1) : Prop :=
  ∃ (n : ℕ) (Λ : ↥plus1 →L[ℂ] EuclideanSpace ℂ (Fin n)) (P : ↥plus1 →L[ℂ] VK.Feature),
    (∀ v, ‖P v‖ ≤ ‖v‖) ∧
    (∀ w : ↥plus1, ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 +
        0.0259 * gSemi (w : Freq.HSK 1) ^ 2 + 0.0074 * mSemi (w : Freq.HSK 1) ^ 2 ≤
        (dRot * inner ℂ w (compressP B w)).re + ‖Λ w‖ ^ 2) ∧
    (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
       (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → ↥plus1)
       (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → VK.Feature),
      (∀ x y w, inner ℂ x (Λ w) - inner ℂ (compressP B (v x y)) w = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * mSemi (v x y : Freq.HSK 1))^2 ≤
        ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))

lemma norm_half_sum_sq {n : ℕ} (x₁ x₂ : EuclideanSpace ℂ (Fin n)) :
    2 * ‖(2⁻¹ : ℂ) • (x₁ + x₂)‖ ^ 2 ≤ ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [norm_smul, mul_pow]
  have h2 : ‖(2⁻¹ : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [h2]
  have h := norm_add_le x₁ x₂
  have h0 := norm_nonneg (x₁ + x₂)
  nlinarith [sq_nonneg (‖x₁‖ - ‖x₂‖), norm_nonneg x₁, norm_nonneg x₂]

/-- **`centreCoreP centreBP` from the k = 1 records**: the k = 1 cell records (lower form) and the 'o' separation
record `SepCertifiedK 1 F M false` (sep-1o.txt, factorisation with `rotUpper 1 false`). -/
theorem centreCoreP_of_sep (F : CellFile 1 true) (M : MeshFile (meshSep 1)) (hD : RecordFacts F M)
    (hR : RowFacts F) (hC : CentreCells.CellCertifiedOne F M) (hfar : CentreCells.FarCertifiedOne)
    (hP : PoincHigh) (hSo : SepCertifiedK 1 F M false) : centreCoreP centreBP := by
  have hlim : 0 ≤ 1 - etaLo - cLo - CentreCells.glOne := by unfold etaLo cLo CentreCells.glOne; norm_num
  have hT : TableOKs (tbl F M) (symK cLo etaLo CentreCells.lmOne 1) (1 - etaLo - cLo - CentreCells.glOne)
      (rotGamma 1 * Freq.kapK 1) :=
    OKs_of_records (cs := F.cells) (kn := M.knots) hlim hD hC hfar hP
  have hplus := plusRep_of_sep F M hT hR hSo
  have hU : 0 ≤ rotUpper 1 false := by norm_num [rotUpper]
  let Λ : ↥plus1 →L[ℂ] EuclideanSpace ℂ (Fin (nrow (tbl F M) + nrow (tbl F M))) :=
    (lam1 (tbl F M) hT.angles (Freq.kapK 1)).comp plus1.subtypeL
  let P : ↥plus1 →L[ℂ] VK.Feature := (VK.em (Freq.kapK 1)).toContinuousLinearMap.comp plus1.subtypeL
  refine ⟨_, Λ, P, fun v => le_of_eq ((VK.em (Freq.kapK 1)).norm_map (v : Freq.HSK 1)), fun w => ?_, ?_⟩
  · have hw := CentreCells.centreKP_one_lower_of_records_lam F M hD hC hfar hP hT.angles (w : Freq.HSK 1)
    rw [inner_compressP, ← centreKP_one]
    exact hw
  · have hrep : ∀ x : EuclideanSpace ℂ (Fin (nrow (tbl F M) + nrow (tbl F M))), ∃ (v : ↥plus1) (T : VK.Feature),
        (∀ w, inner ℂ x (Λ w) - inner ℂ (compressP centreBP v) w = inner ℂ T (P w)) ∧
        ‖T‖ ^ 2 + ((3602879701896397/18014398509481984:ℝ) * ‖v‖) ^ 2 +
          ((5404319552844595/36028797018963968:ℝ) * mSemi (v : Freq.HSK 1)) ^ 2 ≤
          rotUpper 1 false * ‖x‖ ^ 2 +
            ‖inner ℂ (0 : EuclideanSpace ℂ (Fin (nrow (tbl F M) + nrow (tbl F M)))) x‖ ^ 2 := by
      intro x
      obtain ⟨⟨x₁, x₂⟩, rfl⟩ := VK.Parity.exists_append x
      obtain ⟨v, T, hv, hrep, hN⟩ := hplus ((2⁻¹ : ℂ) • (x₁ + x₂))
      refine ⟨⟨v, hv⟩, T, fun w => ?_, ?_⟩
      · have hw : R⁺ (w : Freq.HSK 1) = w := mem_plus1.1 w.2
        have hB : inner ℂ (compressP centreBP ⟨v, hv⟩) w = inner ℂ (Freq.centreKP 1 v) (w : Freq.HSK 1) := by
          rw [← inner_conj_symm, inner_compressP, inner_conj_symm, ← centreKP_one]
        have hL : inner ℂ (VK.Parity.appendL _ _ (x₁, x₂)) (Λ w) =
            inner ℂ x₁ (lam0 (tbl F M) hT.angles (Freq.kapK 1) (w : Freq.HSK 1)) +
              inner ℂ x₂ (lam0 (tbl F M) hT.angles (Freq.kapK 1) (w : Freq.HSK 1)) := by
          show inner ℂ _ (lam1 (tbl F M) hT.angles (Freq.kapK 1) (w : Freq.HSK 1)) = _
          rw [lam1_apply, VK.Parity.inner_appendL, hw]
        have hr := hrep (w : Freq.HSK 1)
        rw [hw] at hr
        have hc : conj (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
        simp only [inner_smul_left, inner_add_left, hc] at hr
        rw [hL, hB]
        show _ = inner ℂ T (VK.em (Freq.kapK 1) (w : Freq.HSK 1))
        linear_combination hr
      · have hx : ‖VK.Parity.appendL _ _ (x₁, x₂)‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := VK.Parity.norm_appendL_sq _
        have hn := norm_half_sum_sq x₁ x₂
        have hv' : ‖(⟨v, hv⟩ : ↥plus1)‖ = ‖v‖ := rfl
        have hm : mSemi ((⟨v, hv⟩ : ↥plus1) : Freq.HSK 1) = Freq.mK 1 v := rfl
        rw [hv', hm, hx, inner_zero_left, norm_zero]
        have := mul_le_mul_of_nonneg_left hn hU
        nlinarith [hN]
    obtain ⟨n', X, Y, S, e, v, T, h1, h2, h3⟩ := VK.Parity.centreClause_of_rep Λ (compressP centreBP) P
      (fun v => mSemi (v : Freq.HSK 1)) (3602879701896397/18014398509481984:ℝ)
      (5404319552844595/36028797018963968:ℝ) (rotUpper 1 false) 0 hrep
    exact ⟨n', X, Y, S, e, v, T, h1, h2, fun x => h3 x (by simp)⟩

/-! ## 4. The clause of `blocks` from the split and the centre statement -/

/-- **The centre clause of `blocks` for Q = `compressP (A.op t)`**, from `centreSplit A B` and `centreCoreP B`. -/
theorem blocksCoreP_op (A : StreamPencil VK.E₁) (B : VK.E₁ →L[ℂ] VK.E₁)
    (hs : centreSplit A B) (hc : centreCoreP B) :
    ∀ t ∈ closedBall (0:ℂ) 1,
    ∃ (n : ℕ) (B' : ↥plus1 →L[ℂ] ↥plus1) (Λ : ↥plus1 →L[ℂ] EuclideanSpace ℂ (Fin n))
         (P : ↥plus1 →L[ℂ] VK.Feature) (g m : ↥plus1 → ℝ) (d : ℂ),
      (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
      (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta 1 : ℂ) * Complex.I ∧
      (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
        ((5404319552844595/18014398509481984:ℝ)-rotGamma 1)*‖w‖^2 ≤
          (d * (inner ℂ w (compressP (A.op t) w) + z)).re + ‖Λ w‖^2) ∧
      (∀ x y, ‖inner ℂ y ((compressP (A.op t) - B') x)‖ ≤
        0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
        (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
      (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
         (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → ↥plus1)
         (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → VK.Feature),
        (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B' (v x y)) w = inner ℂ (T x y) (P w)) ∧
        (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
          ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
          ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
        (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)) := by
  intro t ht
  obtain ⟨R₁, R₂, hA, h1, h2⟩ := hs t ht
  obtain ⟨n, Λ, P, hP, hlow, hfac⟩ := hc
  obtain ⟨hlg, hlm⟩ := BandSector.reserves_k1_cut
  have hA' : compressP (A.op t) = compressP B + compressP R₁ + compressP R₂ := by
    rw [hA]; exact compressP_add3 B R₁ R₂
  have h1' : ∀ v w : ↥plus1, ‖inner ℂ w (compressP R₁ v)‖ ≤ LC * 92 * 0.00000048 * ‖v‖ * ‖w‖ :=
    fun v w => by rw [inner_compressP]; exact h1 (v : Freq.HSK 1) (w : Freq.HSK 1)
  have h1'' : ∀ v w : ↥plus1, ‖inner ℂ w (compressP R₁ v)‖ ≤ LC * 0.00000048 * 92 * ‖v‖ * ‖w‖ := by
    have hDc : LC * 0.00000048 * 92 = LC * 92 * 0.00000048 := by ring
    rw [hDc]; exact h1'
  have h2' : ∀ v w : ↥plus1, ‖inner ℂ w (compressP R₂ v)‖ ≤
      0.03901 / (LC - 0.03901) * gSemi (v : Freq.HSK 1) * gSemi (w : Freq.HSK 1) +
      (0.32 * 0.03901 + LC * 0.0000034) * mSemi (v : Freq.HSK 1) * gSemi (w : Freq.HSK 1) +
      0.005668 * mSemi (v : Freq.HSK 1) * mSemi (w : Freq.HSK 1) :=
    fun v w => by rw [inner_compressP]; exact h2 (v : Freq.HSK 1) (w : Freq.HSK 1)
  refine ⟨n, compressP B, Λ, P, fun v => gSemi (v : Freq.HSK 1), fun v => mSemi (v : Freq.HSK 1), dRot, hP,
    fun v => VK.norm_γ_le (rotKappa 1) (v : Freq.HSK 1), fun v => mSemi_le (v : Freq.HSK 1),
    fun v => norm_nonneg _, fun v => norm_nonneg _, rfl, ?_, ?_, hfac⟩
  · exact Centre.lower_of_centre (compressP B) (compressP (A.op t)) _ _ hA' Λ
      (fun v => gSemi (v : Freq.HSK 1)) (fun v => mSemi (v : Freq.HSK 1)) (fun v => norm_nonneg _)
      (fun v => norm_nonneg _) dRot (θ := 0.023) (by norm_num)
      (Centre.diag_of_bilin _ h1'') h2' hlg hlm hlow
  · exact Centre.compare_of_split (compressP B) (compressP (A.op t)) _ _ hA'
      (fun v => gSemi (v : Freq.HSK 1)) (fun v => mSemi (v : Freq.HSK 1)) h1' h2'

/-! ## 5. Rescaling Q in `spectral_lift`'s data -/

/-- `spectral_lift`'s data with Q holds with c • Q (take c • R). -/
theorem data_smul {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (l : ℝ) (u : Jet ℝ) (z : ℂ) (K N W : E →L[ℂ] E) (V : Jet ℂ → E)
    (Yo : Jet ℂ → G) (Q : G →L[ℂ] G) (c : ℂ)
    (hd : binder_type% data in (spectral_lift l u z K N W V Yo Q)) :
    binder_type% data in (spectral_lift l u z K N W V Yo (c • Q)) := by
  obtain ⟨P, R, S, U, Y, hp, hP, hR, hS, hV, hr⟩ := hd
  refine ⟨P, fun f => c • R f, S, U, Y, fun f p h e => ⟨(hp f p h e).1, ?_⟩, hP, fun v hz hu => ?_, hS, hV, hr⟩
  · show c • R f = 0
    rw [(hp f p h e).2, smul_zero]
  · show c • R _ = c • Q (Yo v)
    rw [hR v hz hu]

/-! ## 6. The binder `blocks` -/

/-- The +1-sector operator of the projected equation at (l, z): the compression of K + zN + lW. -/
def plusOp (W : VK.E₁ →L[ℂ] VK.E₁) (l : ℝ) (z : ℂ) : ↥plus1 →L[ℂ] ↥plus1 :=
  compressP (VK.gradOp (rotKappa 1)) + z • compressP (VK.massOp (rotKappa 1)) + (l : ℂ) • compressP W

/-- (λ_c/l)·(K + zN + lW) at z = `pencilValue l t` is the trial pencil's operator at t. -/
lemma op_eq_plus (TA : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) {l : ℝ} (hl : l ≠ 0) (t : ℂ) :
    compressP ((trialPencil TA W l).op t) = ((LC : ℂ) / l) • plusOp (W l) l (pencilValue l t) := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
  have hLC : (LC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [LC_gt.1])
  have hop : (trialPencil TA W l).op t = ((LC : ℂ) / l) • VK.gradOp (rotKappa 1) +
      (NU + SLOPE * ((l : ℂ) - LC) + t * T0) • VK.massOp (rotKappa 1) + (LC : ℂ) • W l := by
    show VK.pencilL (l : ℂ) (W l) + t • VK.pencilM = _
    unfold VK.pencilL VK.pencilM
    module
  have hz : ((LC : ℂ) / l) * pencilValue l t = NU + SLOPE * ((l : ℂ) - LC) + t * T0 := by
    unfold pencilValue refMu
    field_simp
  have hc : ((LC : ℂ) / l) * (l : ℂ) = LC := by field_simp
  rw [hop]
  refine (compressP_comb _ _ _ _ _ _).trans ?_
  rw [plusOp, smul_add, smul_add, smul_smul, smul_smul, hz, hc]

/-- **The binder `blocks` of `_rem21` from `blocksD` and the k = 1 'o' centre statement.** `blocksD` is `blocks`
with Q the +1 compression of K + zN + lW (`plusOp`) and without the centre clause; the centre clause is
`blocksCoreP_op` with the split `centreSplit_realP` and `centreCoreP centreBP`. -/
theorem blocks_of_centreP (TA : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l)
    (hF : SteadyField o F raw outside) (hP : BaseChangeCertified) (hc : centreCoreP centreBP)
    (blocksD : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (Vv : Jet ℂ → ↥(odd R₁)) (Yo : Jet ℂ → ↥plus1),
        (∀ x, compressL hR₁ (VK.gradOp (rotKappa 1)) x +
            pencilValue l t • compressL hR₁ (VK.massOp (rotKappa 1)) x +
            (l : ℂ) • compressL hR₁ (W l) x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ Vv v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) (compressL hR₁ (VK.gradOp (rotKappa 1)))
          (compressL hR₁ (VK.massOp (rotKappa 1))) (compressL hR₁ (W l)) Vv Yo
          (plusOp (W l) l (pencilValue l t))))) :
    ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (Vv : Jet ℂ → ↥(odd R₁)) (Yo : Jet ℂ → ↥plus1) (Q : ↥plus1 →L[ℂ] ↥plus1),
        (∀ x, compressL hR₁ (VK.gradOp (rotKappa 1)) x +
            pencilValue l t • compressL hR₁ (VK.massOp (rotKappa 1)) x +
            (l : ℂ) • compressL hR₁ (W l) x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ Vv v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) (compressL hR₁ (VK.gradOp (rotKappa 1)))
          (compressL hR₁ (VK.massOp (rotKappa 1))) (compressL hR₁ (W l)) Vv Yo Q)) ∧
        (∃ (n : ℕ) (B : ↥plus1 →L[ℂ] ↥plus1) (Λ : ↥plus1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : ↥plus1 →L[ℂ] VK.Feature) (g m : ↥plus1 → ℝ) (d : ℂ),
          (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
          (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta 1 : ℂ) * Complex.I ∧
          (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
            ((5404319552844595/18014398509481984:ℝ)-rotGamma 1)*‖w‖^2 ≤
              (d * (inner ℂ w (Q w) + z)).re + ‖Λ w‖^2) ∧
          (∀ x y, ‖inner ℂ y ((Q - B) x)‖ ≤
            0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
            (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
          (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → ↥plus1)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → VK.Feature),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) := by
  intro l hl t ht
  obtain ⟨Vv, Yo, h3, hd⟩ := blocksD l hl t ht
  have hls := J_sub_steady hl
  have hl0 : l ≠ 0 := by linarith [hls.1]
  obtain ⟨φ, hs⟩ := steadyCmp_of_field hF hls
  have hsplit : centreSplit (trialPencil TA W l) centreBP :=
    centreSplit_realP TA W ((abs_sub_LC_of hls).trans (by norm_num)) (by rw [hW]) hs hP
  have ht1 : t ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
  refine ⟨Vv, Yo, compressP ((trialPencil TA W l).op t), h3, ?_,
    blocksCoreP_op (trialPencil TA W l) centreBP hsplit hc t ht1⟩
  rw [op_eq_plus TA W hl0 t]
  exact data_smul _ _ _ _ _ _ _ _ _ _ hd

end BlocksCentre
end Karman.Wake

#print axioms Karman.Wake.LowCellsData.plusRep_of_sep
#print axioms Karman.Wake.BlocksCentre.centreCoreP_of_sep
#print axioms Karman.Wake.BlocksCentre.blocksCoreP_op
#print axioms Karman.Wake.BlocksCentre.blocks_of_centreP
