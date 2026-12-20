import Karman.ConcreteWake
import Karman.MoveSlotsCert
import Karman.SpeedCert
import Karman.ConcreteWakeCert
import Karman.BandRem
import Karman.ConcreteWakeRem
import Karman.RemAssembly
import Karman.ConvPtLoc
import Karman.BaseRemOf
import Karman.BaseGradD2
import Karman.RepLocOfLip
import Karman.ConcreteWakeRem7
import Karman.BaseKnotFacts
import Karman.SteadyFieldOf
import Karman.ConcreteWakeRem9
import Karman.SteadyRegOf
import Karman.ConcreteWakeRem10
import Karman.CentreWire
import Karman.ConcreteWakeRem11
import Karman.TrialClauses
import Karman.ConcreteWakeRem12
import Karman.FarAssembly
import Karman.ConcreteWakeRem13
import Karman.LowDischarge
import Karman.KernelClause

/-!
# Theorem A with `low` on the frequency-k pencils

`cylinder_wake_rem13` with the abstract spaces and operators of the harmonics instantiated: HS k := `Freq.HSK k`
(V_κ at κ = `kapK k`), U k l := `Freq.UKz z gs k l` (z the tracked eigenvalue of the real trial pencil, gs l the steady
correction at l). The binder `low` (k = 2…11) is replaced by `hLowCore`: `Freq.lowCore Stress k` for 2 ≤ k ≤ 11,
one statement about the fixed centre operator `centreK k` each (its cells and factorisation are the next (b) premises);
the kernel clause for these U is proved (`hker_of_branch`, KernelClause.lean: the weak identity of the shifted
  equation on interior trial fields, `KernelWeak`, and their density in V_κ, `InteriorDense`).
Everything else of `low` is `low_of_core` (LowWire.lean) through `Freq.low_discharge` (LowDischarge.lean); the frequency
band on Im z, a premise of Main's `low` since 19 Dec 18:30 UTC, is supplied inside the main proof by `tracked_band`.
`rotated`, `blocks` and `second` now speak of HSK 12, HSK 1 and UKz at k = 2.
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology Real InnerProduct
open JetData (monoC)


/-- The instances of the harmonic spaces, synthesized once (each `binder_type%` below would otherwise search them
again for HS := `Freq.HSK`; the signature then exceeds the default heartbeats). -/
abbrev hskNAG (k : ℕ) : NormedAddCommGroup (Freq.HSK k) := inferInstance
abbrev hskIPS (k : ℕ) : InnerProductSpace ℂ (Freq.HSK k) := inferInstance
abbrev hskCS (k : ℕ) : CompleteSpace (Freq.HSK k) := inferInstance
attribute [local instance high] hskNAG hskIPS hskCS

set_option hygiene false in
local notation "HSt" => steadyField_of o F raw outside
  (fun l hl => (wake_branch_of o F raw outside e image difference lift T₀ kernel l hl).2.1)
  (steadyReg_of o F raw outside (wake_branch_of o F raw outside e image difference lift T₀ kernel) hReg₂)


lemma ioo_crossing_sub {l : ℝ} (hl : l ∈ Ioo (23.4639607 : ℝ) 23.4639762) : l ∈ Ioo (23.4607 : ℝ) 23.4672 :=
  ⟨lt_trans (by norm_num) hl.1, lt_trans hl.2 (by norm_num)⟩

set_option hygiene false in
local notation "UC" => fun (k : ℕ) (l : ℝ) => Freq.UKz (tracked (movingScalar (trialPencil TA W)))
  (fun s => correction s (wakeFlow o F raw outside s).vel) k l

set_option hygiene false in
local notation "LOWC" => Freq.low_discharge (St := Stress) (tracked (movingScalar (trialPencil TA W)))
  (fun s => correction s (wakeFlow o F raw outside s).vel) (fun s => (wakeFlow o F raw outside s).vel)
  (fun l hl => steadyCmp_of_field HSt (ioo_crossing_sub hl))
  (BaseC.baseChange_of_premises hMesh hJoin hChart hFW hSW) hLowCore hker

set_option hygiene false in
local notation "LOWK" => rem14_low (Near := Near) (Outer := Outer) (Ann := Ann) (Rows := Rows) (Bounded := Bounded)
  (FullNear := FullNear) (FullOuter := FullOuter) (Dom := Dom) (Cod := Cod) (LocalSpace := LocalSpace)
  (Stress := Stress) (InnerS := InnerS) (Plane := Plane) (Mean := Mean) (Boundary := Boundary) (Flux := Flux)
  (State := State) (Target := Target) (Xw := Xw) TA CA W Wf hChain o F raw outside e hW hWf' image difference lift T₀ kernel hJet hCell hMesh hJoin hChart hFW hSW hCentre hReg₂ hBX h34 h5 blocks hMove steadyDeriv scaleP scaleZ patch speedDeriv galdi hLowCore
  (hker_of_branch (wake_branch_of o F raw outside e image difference lift T₀ kernel)
    (tracked (movingScalar (trialPencil TA W))) (fun l hl => steadyCmp_of_field HSt (ioo_crossing_sub hl)))

set_option hygiene false in
local notation "CW" => cylinder_wake (E := VK.E₁) (Near := Near) (Outer := Outer) (Ann := Ann)
  (Rows := Rows) (Bounded := Bounded) (FullNear := FullNear) (FullOuter := FullOuter) (Dom := Dom)
  (Cod := Cod) (LocalSpace := LocalSpace) (Feature := VK.Feature) (Stress := Stress) (Mass := VK.Mass)
  (HS := Freq.HSK) (MovIn := ℂ) (MovOut := ℂ) (Inner := InnerS) (Plane := Plane) (Mean := Mean)
  (Boundary := Boundary) (Flux := Flux) (State := State) (Target := Target) (Xw := Xw)
  (trialPencil TA W) (trialFrozen TA Wf) hChain o F raw outside e

set_option hygiene false in
local notation "CW₁" => CW image difference lift T₀ kernel (trialV TA) (Compressed.C0 CA)
  (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) hJet (Compression.hCompression_of_cellSum TA CA hCell)

set_option hygiene false in
local notation "CW₁P" =>
  CW₁ (bandData_full TA W Wf (bandData_of_rem TA W Wf (hWfOf o F raw outside W Wf hW hWf') hJet
    hChain (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34)) (bandCore'_of_centre TA o F raw outside W Wf hW hWf' HSt (BaseC.baseChange_of_premises hMesh hJoin hChart hFW hSW) (hTrial_of TA (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) hJet hChain h34 h5 W Wf) hCentre))) (blocks_full TA W o F raw outside blocks)
    (variation_full TA W Wf (hWfOf o F raw outside W Wf hW hWf')
      (variation_of_certified TA W Wf o F raw outside hW hWf' hMove steadyDeriv))

set_option hygiene false in
local notation "SPD" => speed_of_certified TA W Wf o F raw outside hW hWf' hMove speedDeriv

set_option hygiene false in
local notation "CW₂P" => CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ patch SPD galdi UC _ rotated
  Af Bf Cf Hf (Compression.hMass_of_cellMassSum TA CA W hMassCell)

/-- Main's `low` for HS := `Freq.HSK`, U := `Freq.UKz z gs`, as one constant: later binder types then check it
by syntactic equality instead of re-elaborating `low_discharge` against the binder type each time. -/
theorem rem14_low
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
    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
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
    (hCentre : centreCore (St := Stress) centreB)
    (hReg₂ : SteadyReg₂ o F raw outside) (hBX : BaseExtraCertified) (h34 : MoveW.MoveWeights34Certified TA) (h5 : MoveW.Weight5Certified TA)
    (blocks : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (Vv : Jet ℂ → VK.E₁) (Yo : Jet ℂ → Freq.HSK 1) (Q : Freq.HSK 1 →L[ℂ] Freq.HSK 1),
        (∀ x, VK.gradOp (rotKappa 1) x + pencilValue l t • VK.massOp (rotKappa 1) x + (l : ℂ) • W l x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ Vv v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) (VK.gradOp (rotKappa 1)) (VK.massOp (rotKappa 1)) (W l) Vv Yo Q)) ∧
        (∃ (n : ℕ) (B : Freq.HSK 1 →L[ℂ] Freq.HSK 1) (Λ : Freq.HSK 1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : Freq.HSK 1 →L[ℂ] Stress) (g m : Freq.HSK 1 → ℝ) (d : ℂ),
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
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Freq.HSK 1)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))))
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
    (scaleP : binder_type% scaleP  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34)))))
    (scaleZ : binder_type% scaleZ  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP))
    (patch : binder_type% patch  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ))
    (speedDeriv : ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar (trialPencil TA W))) l w →
      ∃ g' : Point → Idx → ℝ, Measurable g' ∧ (∃ B, ∀ x k, |g' x k| ≤ B) ∧
        HasDerivAt (fun s => transOpOf (correction s (wakeFlow o F raw outside s).vel)) (transOpOf g') l ∧
        (∃ K : NNReal, LipschitzWith K g') ∧ (∀ x, radius x = 1 → g' x = 0) ∧
        ∫ x in Annulus.annulus 1600, Annulus.gradSq g' x ≤ 0.00000684 ^ 2 ∧
        (∀ x, x ∉ innerSet → g' x 0 ^ 2 + g' x 1 ^ 2 ≤ 0.000466 ^ 2))
    (galdi : binder_type% galdi  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ patch SPD))
    (hLowCore : ∀ k : ℕ, 2 ≤ k → k < 12 → Freq.lowCore Stress k)
    (hker : ∀ l ∈ Ioo 23.4639607 23.4639762, (tracked (movingScalar (trialPencil TA W)) l).re = 0 →
      ∀ k : ℕ, 2 ≤ k → k < 12 → ∀ v, Shifted l (wakeFlow o F raw outside l).vel
        (k * tracked (movingScalar (trialPencil TA W)) l) v 0 →
        ∃ x, Freq.UKz (tracked (movingScalar (trialPencil TA W)))
          (fun s => correction s (wakeFlow o F raw outside s).vel) k l x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)) :
    binder_type% low in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ patch SPD galdi UC) :=
  LOWC

/-- **Theorem A, `low` on the frequency-k pencils from `lowCore` and the kernel clause.** -/
theorem cylinder_wake_rem14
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
    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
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
    (hCentre : centreCore (St := Stress) centreB)
    (hReg₂ : SteadyReg₂ o F raw outside) (hBX : BaseExtraCertified) (h34 : MoveW.MoveWeights34Certified TA) (h5 : MoveW.Weight5Certified TA)
    (blocks : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (Vv : Jet ℂ → VK.E₁) (Yo : Jet ℂ → Freq.HSK 1) (Q : Freq.HSK 1 →L[ℂ] Freq.HSK 1),
        (∀ x, VK.gradOp (rotKappa 1) x + pencilValue l t • VK.massOp (rotKappa 1) x + (l : ℂ) • W l x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ Vv v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) (VK.gradOp (rotKappa 1)) (VK.massOp (rotKappa 1)) (W l) Vv Yo Q)) ∧
        (∃ (n : ℕ) (B : Freq.HSK 1 →L[ℂ] Freq.HSK 1) (Λ : Freq.HSK 1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : Freq.HSK 1 →L[ℂ] Stress) (g m : Freq.HSK 1 → ℝ) (d : ℂ),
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
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Freq.HSK 1)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))))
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
    (scaleP : binder_type% scaleP  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34)))))
    (scaleZ : binder_type% scaleZ  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP))
    (patch : binder_type% patch  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ))
    (speedDeriv : ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar (trialPencil TA W))) l w →
      ∃ g' : Point → Idx → ℝ, Measurable g' ∧ (∃ B, ∀ x k, |g' x k| ≤ B) ∧
        HasDerivAt (fun s => transOpOf (correction s (wakeFlow o F raw outside s).vel)) (transOpOf g') l ∧
        (∃ K : NNReal, LipschitzWith K g') ∧ (∀ x, radius x = 1 → g' x = 0) ∧
        ∫ x in Annulus.annulus 1600, Annulus.gradSq g' x ≤ 0.00000684 ^ 2 ∧
        (∀ x, x ∉ innerSet → g' x 0 ^ 2 + g' x 1 ^ 2 ≤ 0.000466 ^ 2))
    (galdi : binder_type% galdi  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ patch SPD))
    (hLowCore : ∀ k : ℕ, 2 ≤ k → k < 12 → Freq.lowCore Stress k)
    (rotated : binder_type% rotated  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ patch SPD galdi UC _))
    (Af : binder_type% A  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ patch SPD galdi UC _ rotated))
    (Bf : binder_type% B  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ patch SPD galdi UC _ rotated Af))
    (Cf : binder_type% C  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ patch SPD galdi UC _ rotated Af Bf))
    (Hf : binder_type% H  in (CW₁P (remainders_of_open TA Wf (remOpen_of TA o F raw outside Wf hWf' (ConvPt.convRep_of_repLoc TA (repLoc_knots Base.radialKnotsData Base.angularKnotsData Base.wallKnotData Base.axisKnotData)) hMove HSt (baseRem_of TA hBX h34))) scaleP scaleZ patch SPD galdi UC _ rotated Af Bf Cf))
    (hMassCell : 1.803 ^ 2 < Compression.cellMassSum (Compression.massVec CA) ∧
      Compression.cellMassSum (Compression.massVec CA) < 1.804 ^ 2)
    (means : binder_type% means in (CW₂P))
    (second : binder_type% second in (CW₂P means))
    (periodFredholm : binder_type% periodFredholm in (CW₂P means second))
    (reduction : binder_type% reduction in (CW₂P means second periodFredholm)) :
    CylinderWake :=
  cylinder_wake_rem13 (HS := Freq.HSK) TA CA W Wf hChain o F raw outside e hW hWf' image difference lift T₀ kernel hJet
    hCell hMesh hJoin hChart hFW hSW hCentre hReg₂ hBX h34 h5 blocks hMove steadyDeriv scaleP scaleZ patch speedDeriv
    galdi UC LOWK rotated Af Bf Cf Hf hMassCell means second periodFredholm reduction

#print axioms rem14_low
#print axioms cylinder_wake_rem14

end Karman.Wake
