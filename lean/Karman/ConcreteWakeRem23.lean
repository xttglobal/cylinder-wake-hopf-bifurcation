import Karman.ConcreteWakeRem22
import Karman.FarEnvelope

/-!
# Theorem A with the far premises from one envelope statement

`cylinder_wake_rem22` with the 13 far premises (`FarCertifiedOne` in the k = 1 bundle, `hfars` for k = 2…11,
`hfar12`) replaced by one binder `hEnv : FarEnvelope` (FarEnvelope.lean: for r ≥ 17000 the strain, curl and speed
bounds of the centre field, `rotate.py:exterior()` at karman 26d4411), through `farCertified_of_env` and
`farCertifiedOne_of_env`. The k = 1 bundle is `CentreCells.Records1E` (without its far field). Every other binder is
`_rem22`'s.
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology Real InnerProduct
open JetData (monoC)


attribute [local instance high] hskNAG hskIPS hskCS

attribute [local instance high] plusNAG plusIPS plusCS

set_option hygiene false in
local notation "HSt" => steadyField_of o F raw outside
  (fun l hl => (wake_branch_of o F raw outside e image difference lift T₀ kernel l hl).2.1)
  (steadyReg_of o F raw outside (wake_branch_of o F raw outside e image difference lift T₀ kernel) hReg₂)


set_option hygiene false in
local notation "UC" => fun (k : ℕ) (l : ℝ) => Freq.UKz (tracked (movingScalar (trialPencil TA W)))
  (fun s => correction s (wakeFlow o F raw outside s).vel) k l

set_option hygiene false in
local notation "ROTK" => rot_discharge (St := VK.Feature) (wake_branch_of o F raw outside e image difference lift T₀ kernel)
  (tracked (movingScalar (trialPencil TA W))) (fun l hl => steadyCmp_of_field HSt (ioo_crossing_sub hl))
  (BaseC.baseChange_of_premises hMesh hJoin hChart hFW hSW)
  (LowCellsData.rotCore_of_sep_rows F12 M12 hD12 hR12 hC12 (farCertified_of_env hEnv (k := 12) (by norm_num) le_rfl) hP hSe hSo)

set_option hygiene false in
local notation "CW" => cylinder_wake (E := VK.E₁) (Near := Near) (Outer := Outer) (Ann := Ann)
  (Rows := Rows) (Bounded := Bounded) (FullNear := FullNear) (FullOuter := FullOuter) (Dom := Dom)
  (Cod := Cod) (LocalSpace := LocalSpace) (Feature := VK.Feature) (Stress := VK.Feature) (Mass := VK.Mass)
  (HS := Freq.HSK) (MovIn := ℂ) (MovOut := ℂ) (Inner := InnerS) (Plane := Plane) (Mean := Mean)
  (Boundary := Boundary) (Flux := Flux) (State := State) (Target := Target) (Xw := Xw)
  (trialPencil TA W) (trialFrozen TA Wf) hChain o F raw outside e

set_option hygiene false in
local notation "CW₁" => CW image difference lift T₀ kernel (trialV TA) (Compressed.C0 CA)
  (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) hJet (Compression.hCompression_of_cellSum TA CA hCell)

set_option hygiene false in
local notation "SPD" => speed_of_certified TA W Wf o F raw outside hW hWf' hMove speedDeriv

set_option hygiene false in
local notation "PF" => SectorFacts.sector_parity_facts TA CA W Wf o F raw outside hW hWf'

set_option hygiene false in
local notation "BANDS" => BandSector.bandDataS_of_centreP TA o F raw outside W Wf hW hWf' HSt
  (BaseC.baseChange_of_premises hMesh hJoin hChart hFW hSW)
  (hTrial_of TA (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) hJet hChain h34 h5 W Wf) hCentre
  hJet hChain
  (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))

set_option hygiene false in
local notation "CWS" => cylinder_wake_sector (R := BlocksSector.R₁) (E := VK.E₁) (Near := Near) (Outer := Outer) (Rows := Rows) (Bounded := Bounded)
  (Ann := Ann) (FullNear := FullNear) (FullOuter := FullOuter) (Dom := Dom) (Cod := Cod)
  (LocalSpace := LocalSpace) (Feature := VK.Feature) (Stress := VK.Feature) (Mass := VK.Mass)
  (HS₁ := ↥BlocksSector.plus1) (HS := Freq.HSK) (MovIn := ℂ) (MovOut := ℂ) (Inner := InnerS) (Plane := Plane)
  (Mean := Mean) (Boundary := Boundary) (Flux := Flux) (State := State) (Target := Target) (Xw := Xw)
  BlocksSector.hR₁ (trialPencil TA W) (trialFrozen TA Wf) hChain o F raw outside e

set_option hygiene false in
local notation "CWS₁P" => CWS image difference lift T₀ kernel (trialV TA) (Compressed.C0 CA)
  (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) hJet (Compression.hCompression_of_cellSum TA CA hCell)
  PF.2.1 PF.2.2.1 PF.2.2.2.1 PF.2.2.2.2
    (bandData_rem21 (Near := Near) (Outer := Outer) (Ann := Ann) (Rows := Rows) (Bounded := Bounded)
      (FullNear := FullNear) (FullOuter := FullOuter) (Dom := Dom) (Cod := Cod) (LocalSpace := LocalSpace)
      (InnerS := InnerS) (Plane := Plane) (Mean := Mean) (Boundary := Boundary) (Flux := Flux)
      (State := State) (Target := Target) (Xw := Xw) TA CA W Wf hChain o F raw outside e hW hWf' image difference lift T₀ kernel hJet hCell hMesh
      hJoin hChart hFW hSW (CentreCells.rec1E h1 hEnv) hP hReg₂ hBX h34 h5 hMove) (BlocksSector.blocksS_full TA W o F raw outside
      (blocks_rem22 (Near := Near) (Outer := Outer) (Ann := Ann) (Rows := Rows) (Bounded := Bounded)
      (FullNear := FullNear) (FullOuter := FullOuter) (Dom := Dom) (Cod := Cod) (LocalSpace := LocalSpace)
      (InnerS := InnerS) (Plane := Plane) (Mean := Mean) (Boundary := Boundary) (Flux := Flux)
      (State := State) (Target := Target) (Xw := Xw) TA CA W Wf hChain o F raw outside e hW hWf' image difference lift T₀ kernel hJet hCell hMesh
      hJoin hChart hFW hSW (CentreCells.rec1E h1 hEnv) hP hSo1 hReg₂ hBX h34 h5 blocksD))
    (variation_full TA W Wf (hWfOf o F raw outside W Wf hW hWf')
      (variation_of_certified TA W Wf o F raw outside hW hWf' hMove steadyDeriv))
    (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34)))

set_option hygiene false in
local notation "LOWC" => Freq.low_dischargeP (St := VK.Feature) (tracked (movingScalar (trialPencil TA W)))
  (fun s => correction s (wakeFlow o F raw outside s).vel) (fun s => (wakeFlow o F raw outside s).vel)
  (fun l hl => steadyCmp_of_field HSt (ioo_crossing_sub hl))
  (BaseC.baseChange_of_premises hMesh hJoin hChart hFW hSW)
  (fun k hk2 hk => LowCellsData.lowCoreP_of_sep hk2 (Nat.lt_succ_iff.mp hk) (Fs k) (Ms k) (hDs k hk2 hk) (hRs k hk2 hk)
    (hCs k hk2 hk) (farCertified_of_env hEnv hk2 (by omega)) hP (hSes k hk2 hk) (hSos k hk2 hk))
  (hker_of_branch (wake_branch_of o F raw outside e image difference lift T₀ kernel)
    (tracked (movingScalar (trialPencil TA W))) (fun l hl => steadyCmp_of_field HSt (ioo_crossing_sub hl)))

set_option hygiene false in
local notation "CWS₂P" => CWS₁P scaleP scaleZ patch SPD galdi UC _ _
  Af Bf Cf Hf (Compression.hMass_of_cellMassSum TA CA W hMassCell)

namespace CentreCells
/-- The k = 1 record premises without the far premise (one binder, for the target's heartbeats). -/
structure Records1E (F1 : CellData.CellFile 1 true) (M1 : CellData.MeshFile (CellData.meshSep 1)) : Prop where
  hD : LowCellsData.RecordFacts F1 M1
  hR : LowCellsData.RowFacts F1
  hC : CellCertifiedOne F1 M1
  hSe : SepCertified1 F1 M1

/-- `Records1` from `Records1E` and the envelope. -/
theorem rec1E {F1 : CellData.CellFile 1 true} {M1 : CellData.MeshFile (CellData.meshSep 1)}
    (h : Records1E F1 M1) (hEnv : FarEnvelope) : Records1 F1 M1 :=
  ⟨h.hD, h.hR, h.hC, farCertifiedOne_of_env hEnv, h.hSe⟩
end CentreCells

/-- **Theorem A on the parity sectors, k = 2 … 12 from their records, k = 1 (both parities) from its records, the far field from one envelope.** -/
theorem cylinder_wake_rem23
    (TA : TrialData.TrialArchive) (CA : Compressed.CompressedArchive)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    (hChain : JetChainCertified)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (e : ℝ → Near × Outer → ℝ)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l)
    (hWf' : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z)
    {Ann Rows Bounded : Type} [AddCommGroup Ann] [AddCommGroup Rows] [NormedAddCommGroup Bounded]
    {FullNear FullOuter : Type} [MetricSpace FullNear] [CompleteSpace FullNear]
    [MetricSpace FullOuter] [CompleteSpace FullOuter] [Nonempty (FullNear × FullOuter)]
    {Dom Cod : ℝ → Type} [∀ q, NormedAddCommGroup (Dom q)] [∀ q, NormedSpace ℝ (Dom q)]
    [∀ q, NormedAddCommGroup (Cod q)] [∀ q, NormedSpace ℝ (Cod q)]
    [∀ q, CompleteSpace (Dom q)] [∀ q, CompleteSpace (Cod q)]
    {LocalSpace : ℝ → Type} [∀ q, TopologicalSpace (LocalSpace q)]
    {InnerS : Type} [NormedAddCommGroup InnerS] [NormedSpace ℝ InnerS]
    {Plane : Type} [NormedAddCommGroup Plane] [InnerProductSpace ℝ Plane]
    {Mean Boundary Flux : Type} [AddCommGroup Mean] [Module ℝ Mean]
    [NormedAddCommGroup Boundary] [NormedSpace ℝ Boundary]
    [NormedAddCommGroup Flux] [NormedSpace ℝ Flux]
    {State Target : ℝ → Type}
    [∀ q, NormedAddCommGroup (State q)] [∀ q, NormedSpace ℝ (State q)] [∀ q, CompleteSpace (State q)]
    [∀ q, NormedAddCommGroup (Target q)] [∀ q, NormedSpace ℝ (Target q)] [∀ q, CompleteSpace (Target q)]
    {Xw : Type} [NormedAddCommGroup Xw] [NormedSpace ℝ Xw] [CompleteSpace Xw]
    (image : binder_type% image in (CW))
    (difference : binder_type% difference in (CW image))
    (lift : binder_type% lift in (CW image difference))
    (T₀ : binder_type% T₀ in (CW image difference lift))
    (kernel : binder_type% kernel in (CW image difference lift T₀))
    (hJet : binder_type% hJet in (CW image difference lift T₀ kernel (trialV TA) (Compressed.C0 CA)
      (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA)))
    (hCell : ∀ l ≤ 1, ∀ j ∈ [0,1,3], Compression.cellSum (Compression.compDiff TA CA l j) < nano l j ^ 2)
    (hMesh : MeshChangeCertified) (hJoin : JoinSplineCertified) (hChart : BaseC.ChartRestCertified)
    (hFW : BaseC.FluxWords) (hSW : BaseC.SlopeWords)
    (F1 : CellData.CellFile 1 true) (M1 : CellData.MeshFile (CellData.meshSep 1))
    (h1 : CentreCells.Records1E F1 M1) (hP : LowCellsData.PoincHigh) (hEnv : FarEnvelope) (hSo1 : LowCellsData.SepCertifiedK 1 F1 M1 false)
    (hReg₂ : SteadyReg₂ o F raw outside) (hBX : BaseExtraCertified) (h34 : MoveW.MoveWeights34Certified TA) (h5 : MoveW.Weight5Certified TA)
    (blocksD : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (Vv : Jet ℂ → ↥(Sector.odd BlocksSector.R₁)) (Yo : Jet ℂ → ↥BlocksSector.plus1),
        (∀ x, Sector.compressL BlocksSector.hR₁ (VK.gradOp (rotKappa 1)) x +
            pencilValue l t • Sector.compressL BlocksSector.hR₁ (VK.massOp (rotKappa 1)) x +
            (l : ℂ) • Sector.compressL BlocksSector.hR₁ (W l) x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ Vv v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) (Sector.compressL BlocksSector.hR₁ (VK.gradOp (rotKappa 1)))
          (Sector.compressL BlocksSector.hR₁ (VK.massOp (rotKappa 1)))
          (Sector.compressL BlocksSector.hR₁ (W l)) Vv Yo
          (BlocksCentre.plusOp (W l) l (pencilValue l t)))))
    (hMove : MoveW.MoveWeightsCertified TA)
    (steadyDeriv : ∀ l ∈ J, ∃ (g' : ℝ → Point → Idx → ℝ) (u : Set ℝ),
      let g := fun s => correction s (wakeFlow o F raw outside s).vel
      (∀ s, Measurable (g s)) ∧ (∀ s, Measurable (g' s)) ∧ (∀ s, ∃ B, ∀ x k, |g s x k| ≤ B) ∧
      (∀ s, ∃ B, ∀ x k, |g' s x k| ≤ B) ∧ u ∈ 𝓝 l ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
        |g s' x k - g s x k - (s' - s) * g' s x k| ≤ ε * |s' - s|) ∧
      (∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |g' s' x k - g' s x k| ≤ ε) ∧
      (∃ K : NNReal, LipschitzWith K (g' l)) ∧ (∀ x, radius x = 1 → g' l x = 0) ∧
      ∫ x in Annulus.annulus 1600, Annulus.gradSq (g' l) x ≤ 0.000334 ^ 2 ∧
      (∀ x, x ∉ innerSet → g' l x 0 ^ 2 + g' l x 1 ^ 2 ≤ 0.00920 ^ 2))
    (scaleP : binder_type% scaleP  in (CWS₁P))
    (scaleZ : binder_type% scaleZ  in (CWS₁P scaleP))
    (patch : binder_type% patch  in (CWS₁P scaleP scaleZ))
    (speedDeriv : ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar (trialPencil TA W))) l w →
      ∃ g' : Point → Idx → ℝ, Measurable g' ∧ (∃ B, ∀ x k, |g' x k| ≤ B) ∧
        HasDerivAt (fun s => transOpOf (correction s (wakeFlow o F raw outside s).vel)) (transOpOf g') l ∧
        (∃ K : NNReal, LipschitzWith K g') ∧ (∀ x, radius x = 1 → g' x = 0) ∧
        ∫ x in Annulus.annulus 1600, Annulus.gradSq g' x ≤ 0.00000684 ^ 2 ∧
        (∀ x, x ∉ innerSet → g' x 0 ^ 2 + g' x 1 ^ 2 ≤ 0.000466 ^ 2))
    (galdi : binder_type% galdi  in (CWS₁P scaleP scaleZ patch SPD))
    (Fs : ∀ k : ℕ, CellData.CellFile k true) (Ms : ∀ k : ℕ, CellData.MeshFile (CellData.meshSep k))
    (hDs : ∀ k : ℕ, 2 ≤ k → k < 12 → LowCellsData.RecordFacts (Fs k) (Ms k))
    (hRs : ∀ k : ℕ, 2 ≤ k → k < 12 → LowCellsData.RowFacts (Fs k))
    (hCs : ∀ k : ℕ, 2 ≤ k → k < 12 → LowCellsData.CellCertified k (Fs k) (Ms k))
    (hSes : ∀ k : ℕ, 2 ≤ k → k < 12 → LowCellsData.SepCertifiedK k (Fs k) (Ms k) true)
    (hSos : ∀ k : ℕ, 2 ≤ k → k < 12 → LowCellsData.SepCertifiedK k (Fs k) (Ms k) false)
    (F12 : CellData.CellFile 12 true) (M12 : CellData.MeshFile (CellData.meshSep 12))
    (hD12 : LowCellsData.RecordFacts F12 M12) (hR12 : LowCellsData.RowFacts F12)
    (hC12 : LowCellsData.CellCertified 12 F12 M12)
    (hSe : LowCellsData.SepCertified12 F12 M12 true) (hSo : LowCellsData.SepCertified12 F12 M12 false)
    (Af : binder_type% A  in (CWS₁P scaleP scaleZ patch SPD galdi UC _ _))
    (Bf : binder_type% B  in (CWS₁P scaleP scaleZ patch SPD galdi UC _ _ Af))
    (Cf : binder_type% C  in (CWS₁P scaleP scaleZ patch SPD galdi UC _ _ Af Bf))
    (Hf : binder_type% H  in (CWS₁P scaleP scaleZ patch SPD galdi UC _ _ Af Bf Cf))
    (hMassCell : 1.803 ^ 2 < Compression.cellMassSum (Compression.massVec CA) ∧
      Compression.cellMassSum (Compression.massVec CA) < 1.804 ^ 2)
    (means : binder_type% means in (CWS₂P))
    (second : binder_type% second in (CWS₂P means))
    (periodFredholm : binder_type% periodFredholm in (CWS₂P means second))
    (reduction : binder_type% reduction in (CWS₂P means second periodFredholm)) :
    CylinderWake :=
  CWS₁P scaleP scaleZ patch SPD galdi UC LOWC ROTK Af Bf Cf Hf
    (Compression.hMass_of_cellMassSum TA CA W hMassCell) means second periodFredholm reduction

#print axioms cylinder_wake_rem23
#print axioms CentreCells.rec1E

end Karman.Wake
