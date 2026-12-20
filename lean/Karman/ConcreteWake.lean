import Karman.Main
import Karman.MassBound
import Karman.FeatureMap
import Karman.StressColumns
import Karman.BaseComplex
import Karman.BaseVariation

/-! # `cylinder_wake` on the concrete objects

The abstract `E, V, C₀, Feature, em` of `cylinder_wake` are replaced by the Lean-defined
`E₁ = V_κ(rotKappa 1)`, the archive trials `trialV TA`, the compressed trials `C0 CA` and the curl
feature isometry `em (rotKappa 1)`; the pencils are `trialPencil TA W` and `trialFrozen TA Wf`.
`hCompression` and `hMass` are replaced by their certified cell-sum premises (`hCompression_of_cellSum`,
`hMass_of_cellMassSum`): the integrals that the verified kernel of `modes.py:compression()` encloses.

The stress columns are `Stress.rT TA` (`StressColumns.lean`: the flat features of the true stress fields; their
L² membership is proved, `stress_memLp_uncond`, so the definition's `else 0` branch never fires: `rT_eq_uncond`). Still
parameters here: the transport blocks `W`, `Wf`. The intended blocks carry the steady correction g (paper eq. (pencil), "hold g fixed at its
real centre"): W l = LC·𝒯(e₁ + C(l) + g(l)), Wf l z = LC·𝒯(e₁ + C(z) + g(l))
(`notes/lean/transport-blocks-spec.md`), not `baseTransport` alone.

Every binder type below is spliced by `binder_type%` from `cylinder_wake` applied to the concrete objects and
the earlier binders, so the kernel sees exactly the expression of `cylinder_wake`'s own hypothesis.
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology Real InnerProduct
open JetData (monoC)

set_option hygiene false in
/-- `cylinder_wake` with every implicit type named and the concrete objects supplied. -/
local notation "CW" => cylinder_wake (E := VK.E₁) (Near := Near) (Outer := Outer) (Ann := Ann)
  (Rows := Rows) (Bounded := Bounded) (FullNear := FullNear) (FullOuter := FullOuter) (Dom := Dom)
  (Cod := Cod) (LocalSpace := LocalSpace) (Feature := VK.Feature) (Stress := Stress) (Mass := VK.Mass)
  (HS := HS) (MovIn := MovIn) (MovOut := MovOut) (Inner := InnerS) (Plane := Plane) (Mean := Mean)
  (Boundary := Boundary) (Flux := Flux) (State := State) (Target := Target) (Xw := Xw)
  (trialPencil TA W) (trialFrozen TA Wf) hChain o F raw outside e

set_option hygiene false in
local notation "CW₁" => CW image difference lift T₀ kernel (trialV TA) (Compressed.C0 CA)
  (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) hJet (Compression.hCompression_of_cellSum TA CA hCell)

set_option hygiene false in
local notation "CW₂" => CW₁ bandData blocks variation remainders scaleP scaleZ patch speed galdi U low rotated
  Af Bf Cf Hf (Compression.hMass_of_cellMassSum TA CA W hMassCell)

/-- **Theorem A on the concrete trial objects.** `cylinder_wake` with E = V_κ(rotKappa 1), V = `trialV TA`,
C₀ = `C0 CA`, em = the curl feature isometry, the pencils built from the archive trials, and `hCompression`,
`hMass` replaced by the certified cell sums. -/
theorem cylinder_wake_concrete
    (TA : TrialData.TrialArchive) (CA : Compressed.CompressedArchive)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    (hChain : JetChainCertified)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (e : ℝ → Near × Outer → ℝ)
    {Ann Rows Bounded : Type} [AddCommGroup Ann] [AddCommGroup Rows] [NormedAddCommGroup Bounded]
    {FullNear FullOuter : Type} [MetricSpace FullNear] [CompleteSpace FullNear]
    [MetricSpace FullOuter] [CompleteSpace FullOuter] [Nonempty (FullNear × FullOuter)]
    {Dom Cod : ℝ → Type} [∀ q, NormedAddCommGroup (Dom q)] [∀ q, NormedSpace ℝ (Dom q)]
    [∀ q, NormedAddCommGroup (Cod q)] [∀ q, NormedSpace ℝ (Cod q)]
    [∀ q, CompleteSpace (Dom q)] [∀ q, CompleteSpace (Cod q)]
    {LocalSpace : ℝ → Type} [∀ q, TopologicalSpace (LocalSpace q)]
    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
    {HS : ℕ → Type}
    [∀ k, NormedAddCommGroup (HS k)] [∀ k, InnerProductSpace ℂ (HS k)] [∀ k, CompleteSpace (HS k)]
    {MovIn MovOut : Type} [NormedAddCommGroup MovIn] [NormedSpace ℝ MovIn]
    [NormedAddCommGroup MovOut] [NormedSpace ℝ MovOut]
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
    (bandData : binder_type% bandData in (CW₁))
    (blocks : binder_type% blocks in (CW₁ bandData))
    (variation : binder_type% variation in (CW₁ bandData blocks))
    (remainders : binder_type% remainders in (CW₁ bandData blocks variation))
    (scaleP : binder_type% scaleP in (CW₁ bandData blocks variation remainders))
    (scaleZ : binder_type% scaleZ in (CW₁ bandData blocks variation remainders scaleP))
    (patch : binder_type% patch in (CW₁ bandData blocks variation remainders scaleP scaleZ))
    (speed : binder_type% speed in (CW₁ bandData blocks variation remainders scaleP scaleZ patch))
    (galdi : binder_type% galdi in (CW₁ bandData blocks variation remainders scaleP scaleZ patch speed))
    (U : binder_type% U in (CW₁ bandData blocks variation remainders scaleP scaleZ patch speed galdi))
    (low : binder_type% low in (CW₁ bandData blocks variation remainders scaleP scaleZ patch speed galdi U))
    (rotated : binder_type% rotated in (CW₁ bandData blocks variation remainders scaleP scaleZ patch speed galdi U low))
    (Af : binder_type% A in (CW₁ bandData blocks variation remainders scaleP scaleZ patch speed galdi U low rotated))
    (Bf : binder_type% B in (CW₁ bandData blocks variation remainders scaleP scaleZ patch speed galdi U low rotated Af))
    (Cf : binder_type% C in (CW₁ bandData blocks variation remainders scaleP scaleZ patch speed galdi U low rotated Af Bf))
    (Hf : binder_type% H in (CW₁ bandData blocks variation remainders scaleP scaleZ patch speed galdi U low rotated Af Bf Cf))
    (hMassCell : 1.803 ^ 2 < Compression.cellMassSum (Compression.massVec CA) ∧
      Compression.cellMassSum (Compression.massVec CA) < 1.804 ^ 2)
    (means : binder_type% means in (CW₂))
    (second : binder_type% second in (CW₂ means))
    (periodFredholm : binder_type% periodFredholm in (CW₂ means second))
    (reduction : binder_type% reduction in (CW₂ means second periodFredholm)) :
    CylinderWake :=
  CW₂ means second periodFredholm reduction

#print axioms cylinder_wake_concrete

/-- `blocks` of `cylinder_wake` for the concrete real pencil, from its trimmed form: K = 𝒦, N = 𝒩, W = W l and the
first two conjuncts by definition (`realPencil_blocks_shape`). -/
theorem blocks_full (TA : TrialData.TrialArchive) (Wt : ℝ → VK.E₁ →L[ℂ] VK.E₁)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
    {HS : ℕ → Type}
    [∀ k, NormedAddCommGroup (HS k)] [∀ k, InnerProductSpace ℂ (HS k)] [∀ k, CompleteSpace (HS k)]
    (blocks : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (Vv : Jet ℂ → VK.E₁) (Yo : Jet ℂ → HS 1) (Q : HS 1 →L[ℂ] HS 1),
        (∀ x, VK.gradOp (rotKappa 1) x + pencilValue l t • VK.massOp (rotKappa 1) x + (l : ℂ) • Wt l x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ Vv v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) (VK.gradOp (rotKappa 1)) (VK.massOp (rotKappa 1)) (Wt l) Vv Yo Q)) ∧
        (∃ (n : ℕ) (B : HS 1 →L[ℂ] HS 1) (Λ : HS 1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : HS 1 →L[ℂ] Stress) (g m : HS 1 → ℝ) (d : ℂ),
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
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HS 1)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)))) :
    ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (K N W : VK.E₁ →L[ℂ] VK.E₁) (V : Jet ℂ → VK.E₁) (Yo : Jet ℂ → HS 1) (Q : HS 1 →L[ℂ] HS 1),
        (trialPencil TA Wt l).L = ((LC : ℂ) / l) • K + (NU + SLOPE * ((l : ℂ) - LC)) • N + (LC : ℂ) • W ∧
        (trialPencil TA Wt l).M = (T0 : ℂ) • N ∧
        (∀ x, K x + pencilValue l t • N x + (l : ℂ) • W x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ V v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) K N W V Yo Q)) ∧
        (∃ (n : ℕ) (B : HS 1 →L[ℂ] HS 1) (Λ : HS 1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : HS 1 →L[ℂ] Stress) (g m : HS 1 → ℝ) (d : ℂ),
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
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HS 1)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) := by
  intro l hl t ht
  obtain ⟨Vv, Yo, Q, h3, hd, hq⟩ := blocks l hl t ht
  exact ⟨VK.gradOp (rotKappa 1), VK.massOp (rotKappa 1), Wt l, Vv, Yo, Q,
    (VK.realPencil_blocks_shape (trialV TA) Wt l).1, (VK.realPencil_blocks_shape (trialV TA) Wt l).2, h3, hd, hq⟩

/-- `variation` of `cylinder_wake` for the concrete pencils, from C¹ of W, holomorphy of Wf l and the movement
bound; frozen = real at the centre from `hWf`, the rest by `ConcretePencil`. -/
theorem variation_full (TA : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁)
    (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁) (hWf : ∀ l : ℝ, Wf l l = W l)
    {MovIn MovOut : Type} [NormedAddCommGroup MovIn] [NormedSpace ℝ MovIn]
    [NormedAddCommGroup MovOut] [NormedSpace ℝ MovOut]
    (variation : ∀ l ∈ J,
      ContDiffAt ℝ 1 W l ∧ (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (Wf l) z) ∧
      let A := trialPencil TA W l
      let t := selected A.scalar
      let Wm := movement (trialPencil TA W) (trialFrozen TA Wf) l
      binder_type% data in (move_pair (G := MovIn) (H := MovOut)
        Wm (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920)) :
    ∀ l ∈ J,
      trialFrozen TA Wf l l = trialPencil TA W l ∧ ContDiffAt ℝ 1 (fun s => (trialPencil TA W s).L) l ∧
      (∀ s, (trialPencil TA W s).M = (trialPencil TA W l).M) ∧
      (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (fun s => (trialFrozen TA Wf l s).L) z) ∧
      (∀ s, (trialFrozen TA Wf l s).M = (trialPencil TA W l).M) ∧
      let A := trialPencil TA W l
      let t := selected A.scalar
      let W := movement (trialPencil TA W) (trialFrozen TA Wf) l
      binder_type% data in (move_pair (G := MovIn) (H := MovOut)
        W (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920) := by
  intro l hl
  obtain ⟨hW, hWz, hmove⟩ := variation l hl
  have hl0 : (l : ℝ) ≠ 0 := by
    have := hl.1; norm_num at this ⊢; linarith
  refine ⟨VK.frozen_at_centre (trialV TA) W Wf l (hWf l),
    VK.realPencil_L_contDiffAt (trialV TA) W hl0 hW, fun s => VK.realPencil_M (trialV TA) W l s,
    fun z hz => VK.frozenPencil_L_contDiffAt (trialV TA) Wf l ?_ (hWz z hz),
    fun s => VK.frozenPencil_M (trialV TA) W Wf l s, hmove⟩
  intro h0
  rw [h0, Metric.mem_closedBall, dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hz
  have h1 := hl.1
  have h2 : (0:ℝ) < l := by norm_num at h1 ⊢; linarith
  rw [abs_of_pos h2] at hz
  norm_num at h1 hz; linarith

set_option hygiene false in
/-- `CW₁` with `blocks` and `variation` supplied from their trimmed forms (`blocks_full`, `variation_full`). -/
local notation "CW₁S" =>
  CW₁ bandData (blocks_full TA W o F raw outside blocks) (variation_full TA W Wf hWf variation)


set_option hygiene false in
local notation "CW₂S" => CW₁S remainders scaleP scaleZ patch speed galdi U low rotated
  Af Bf Cf Hf (Compression.hMass_of_cellMassSum TA CA W hMassCell)

/-- **Theorem A on the concrete objects, definitional clauses discharged.** As `cylinder_wake_concrete`, with
`blocks` reduced to the null-stream lift, the spectral-lift data and the odd block for K = 𝒦, N = 𝒩, W = W l
(its first two conjuncts are `realPencil_blocks_shape`), and `variation` reduced to C¹ of W, holomorphy of Wf l
on the disc and the movement bound (frozen = real at the centre from `hWf`, M constant and the smoothness of the
other terms of L are `ConcretePencil` lemmas). -/
theorem cylinder_wake_concrete_shape
    (TA : TrialData.TrialArchive) (CA : Compressed.CompressedArchive)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁) (hWf : ∀ l : ℝ, Wf l l = W l)
    (hChain : JetChainCertified)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (e : ℝ → Near × Outer → ℝ)
    {Ann Rows Bounded : Type} [AddCommGroup Ann] [AddCommGroup Rows] [NormedAddCommGroup Bounded]
    {FullNear FullOuter : Type} [MetricSpace FullNear] [CompleteSpace FullNear]
    [MetricSpace FullOuter] [CompleteSpace FullOuter] [Nonempty (FullNear × FullOuter)]
    {Dom Cod : ℝ → Type} [∀ q, NormedAddCommGroup (Dom q)] [∀ q, NormedSpace ℝ (Dom q)]
    [∀ q, NormedAddCommGroup (Cod q)] [∀ q, NormedSpace ℝ (Cod q)]
    [∀ q, CompleteSpace (Dom q)] [∀ q, CompleteSpace (Cod q)]
    {LocalSpace : ℝ → Type} [∀ q, TopologicalSpace (LocalSpace q)]
    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
    {HS : ℕ → Type}
    [∀ k, NormedAddCommGroup (HS k)] [∀ k, InnerProductSpace ℂ (HS k)] [∀ k, CompleteSpace (HS k)]
    {MovIn MovOut : Type} [NormedAddCommGroup MovIn] [NormedSpace ℝ MovIn]
    [NormedAddCommGroup MovOut] [NormedSpace ℝ MovOut]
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
    (bandData : binder_type% bandData in (CW₁))
    (blocks : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (Vv : Jet ℂ → VK.E₁) (Yo : Jet ℂ → HS 1) (Q : HS 1 →L[ℂ] HS 1),
        (∀ x, VK.gradOp (rotKappa 1) x + pencilValue l t • VK.massOp (rotKappa 1) x + (l : ℂ) • W l x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ Vv v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) (VK.gradOp (rotKappa 1)) (VK.massOp (rotKappa 1)) (W l) Vv Yo Q)) ∧
        (∃ (n : ℕ) (B : HS 1 →L[ℂ] HS 1) (Λ : HS 1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : HS 1 →L[ℂ] Stress) (g m : HS 1 → ℝ) (d : ℂ),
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
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HS 1)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))))
    (variation : ∀ l ∈ J,
      ContDiffAt ℝ 1 W l ∧ (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (Wf l) z) ∧
      let A := trialPencil TA W l
      let t := selected A.scalar
      let Wm := movement (trialPencil TA W) (trialFrozen TA Wf) l
      binder_type% data in (move_pair (G := MovIn) (H := MovOut)
        Wm (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920))
    (remainders : binder_type% remainders in (CW₁S))
    (scaleP : binder_type% scaleP in (CW₁S remainders))
    (scaleZ : binder_type% scaleZ in (CW₁S remainders scaleP))
    (patch : binder_type% patch in (CW₁S remainders scaleP scaleZ))
    (speed : binder_type% speed in (CW₁S remainders scaleP scaleZ patch))
    (galdi : binder_type% galdi in (CW₁S remainders scaleP scaleZ patch speed))
    (U : binder_type% U in (CW₁S remainders scaleP scaleZ patch speed galdi))
    (low : binder_type% low in (CW₁S remainders scaleP scaleZ patch speed galdi U))
    (rotated : binder_type% rotated in (CW₁S remainders scaleP scaleZ patch speed galdi U low))
    (Af : binder_type% A in (CW₁S remainders scaleP scaleZ patch speed galdi U low rotated))
    (Bf : binder_type% B in (CW₁S remainders scaleP scaleZ patch speed galdi U low rotated Af))
    (Cf : binder_type% C in (CW₁S remainders scaleP scaleZ patch speed galdi U low rotated Af Bf))
    (Hf : binder_type% H in (CW₁S remainders scaleP scaleZ patch speed galdi U low rotated Af Bf Cf))
    (hMassCell : 1.803 ^ 2 < Compression.cellMassSum (Compression.massVec CA) ∧
      Compression.cellMassSum (Compression.massVec CA) < 1.804 ^ 2)
    (means : binder_type% means in (CW₂S))
    (second : binder_type% second in (CW₂S means))
    (periodFredholm : binder_type% periodFredholm in (CW₂S means second))
    (reduction : binder_type% reduction in (CW₂S means second periodFredholm)) :
    CylinderWake :=
  cylinder_wake_concrete TA CA W Wf hChain o F raw outside e image difference lift T₀ kernel hJet hCell
    bandData (blocks_full TA W o F raw outside blocks) (variation_full TA W Wf hWf variation) remainders
    scaleP scaleZ patch speed galdi U low rotated Af Bf Cf Hf hMassCell means second periodFredholm reduction

#print axioms cylinder_wake_concrete_shape

/-- `bandData` of `cylinder_wake` for the concrete pencils from its trimmed form: the trial polynomials, the
factorisation U 0 = r•u, the mass clause with ι = `VK.ι` hold by definition (`pencilAt_band_shape`, `mass_clause`),
and ‖u‖ = ‖z‖ = 1 reduce to U 0 ≠ 0, Z 0 ≠ 0. -/
theorem bandData_full (TA : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁)
    (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
    (bandData :
      let band := fun (A : StreamPencil VK.E₁) (s : ℂ) (d₀ e₀ f₀ : ℝ) =>
        (A.U 0 ≠ 0 ∧ A.Z 0 ≠ 0 ∧
        ‖VK.ι (rotKappa 1) (A.U 0)‖ ≤ chainWeightU ∧ ‖VK.ι (rotKappa 1) (A.Z 0)‖ ≤ chainWeightZ ∧
        ∀ t ∈ closedBall (0:ℂ) 1,
          (∃ (n : ℕ) (B : VK.E₁ →L[ℂ] VK.E₁) (Λ : VK.E₁ →L[ℂ] EuclideanSpace ℂ (Fin n))
               (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : VK.E₁ →L[ℂ] Stress) (g m : VK.E₁ → ℝ) (d : ℂ),
            (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
            (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta 1 : ℂ) * Complex.I ∧
            (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
              ((5404319552844595/18014398509481984:ℝ)-rotGamma 1)*‖w‖^2 ≤
                (d * (inner ℂ w (A.op t w) + z)).re + ‖Λ w‖^2) ∧
            (∀ x y, ‖inner ℂ y ((A.op t - B) x)‖ ≤
              0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
              (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
            (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
               (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
               (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
               (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → VK.E₁)
               (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
              (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
              (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
                ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
                ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
              (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
                  ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
          ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i‖ ≤ d₀ ∧
          ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 1 i‖ ≤ e₀ ∧
          ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
            ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i)‖ ≤ f₀)
      (∀ l ∈ J, ∀ᶠ x in 𝓝 l, band (trialPencil TA W x) (scaled x) chainDReal chainEReal chainFReal) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014),
        band (trialFrozen TA Wf l z) ((z - (LC:ℂ)) / (H0:ℂ)) chainDFrozen chainEFrozen chainFFrozen)) :
      let band := fun (A : StreamPencil VK.E₁) (s : ℂ) (d₀ e₀ f₀ : ℝ) =>
        (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
        (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC s t j • trialV TA 0 j) ∧
        (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star s) t j • trialV TA 1 j) ∧
        (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
        ∃ ι : VK.E₁ →ₗ[ℂ] VK.Mass, (∀ x, ‖ι x‖ ≤ ‖x‖ / massScale) ∧
        (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ)*inner ℂ (ι y) (ι x)) ∧
        ‖ι (A.U 0)‖ ≤ chainWeightU ∧ ‖ι (A.Z 0)‖ ≤ chainWeightZ ∧
        ∀ t ∈ closedBall (0:ℂ) 1,
          (∃ (n : ℕ) (B : VK.E₁ →L[ℂ] VK.E₁) (Λ : VK.E₁ →L[ℂ] EuclideanSpace ℂ (Fin n))
               (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : VK.E₁ →L[ℂ] Stress) (g m : VK.E₁ → ℝ) (d : ℂ),
            (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
            (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta 1 : ℂ) * Complex.I ∧
            (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
              ((5404319552844595/18014398509481984:ℝ)-rotGamma 1)*‖w‖^2 ≤
                (d * (inner ℂ w (A.op t w) + z)).re + ‖Λ w‖^2) ∧
            (∀ x y, ‖inner ℂ y ((A.op t - B) x)‖ ≤
              0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
              (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
            (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
               (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
               (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
               (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → VK.E₁)
               (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
              (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
              (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
                ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
                ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
              (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
                  ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
          ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i‖ ≤ d₀ ∧
          ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 1 i‖ ≤ e₀ ∧
          ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
            ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i)‖ ≤ f₀)
      (∀ l ∈ J, ∀ᶠ x in 𝓝 l, band (trialPencil TA W x) (scaled x) chainDReal chainEReal chainFReal) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014),
        band (trialFrozen TA Wf l z) ((z - (LC:ℂ)) / (H0:ℂ)) chainDFrozen chainEFrozen chainFFrozen) := by
  dsimp only at bandData ⊢
  obtain ⟨hr, hf⟩ := bandData
  constructor
  · intro l hl
    filter_upwards [hr l hl] with x hx
    obtain ⟨hU, hZ, hwU, hwZ, hrest⟩ := hx
    obtain ⟨s1, s2, s3, s4, s5⟩ := VK.pencilAt_band_shape (trialV TA) (x : ℂ) (W x)
    refine ⟨s4 hU, s5 hZ, fun t => ?_, fun t => ?_, s3, (VK.ι (rotKappa 1)).toLinearMap, VK.mass_clause.1,
      fun x y => VK.mass_clause.2 x y, hwU, hwZ, hrest⟩
    · rw [VK.scaled_cast]; exact s1 t
    · rw [VK.scaled_cast]; exact s2 t
  · intro l hl
    filter_upwards [hf l hl] with z hz
    obtain ⟨hU, hZ, hwU, hwZ, hrest⟩ := hz
    obtain ⟨s1, s2, s3, s4, s5⟩ := VK.pencilAt_band_shape (trialV TA) z (Wf l z)
    exact ⟨s4 hU, s5 hZ, s1, s2, s3, (VK.ι (rotKappa 1)).toLinearMap, VK.mass_clause.1,
      fun x y => VK.mass_clause.2 x y, hwU, hwZ, hrest⟩

/-- The concrete blocks agree at the real centre (`frozenWae_centre`). -/
theorem hWfOf {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁)
    (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l)
    (hWf' : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z) :
    ∀ l : ℝ, Wf l l = W l := by
  intro l; subst hW hWf'; exact frozenWae_centre _ l

set_option hygiene false in
local notation "CW₁P" =>
  CW₁ (bandData_full TA W Wf bandData) (blocks_full TA W o F raw outside blocks)
    (variation_full TA W Wf (hWfOf o F raw outside W Wf hW hWf') variation)

set_option hygiene false in
local notation "CW₂P" => CW₁P remainders scaleP scaleZ patch speed galdi U low rotated
  Af Bf Cf Hf (Compression.hMass_of_cellMassSum TA CA W hMassCell)

/-- **Theorem A on the concrete objects with the paper's transport blocks**: W l = 𝒯(e₁ + C(l) + g(l)) and
Wf l z = W l + 𝒯_ℂ(C(z) − C(l)) (`frozenWae`: the transport of an essentially bounded field), g(l) the correction of the steady branch `wakeFlow` (paper eq. (pencil), g held
at its real centre on each disc). The pins `hW`, `hWf'` fix the blocks; every premise is about these objects. -/
theorem cylinder_wake_concrete_blocks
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
    {HS : ℕ → Type}
    [∀ k, NormedAddCommGroup (HS k)] [∀ k, InnerProductSpace ℂ (HS k)] [∀ k, CompleteSpace (HS k)]
    {MovIn MovOut : Type} [NormedAddCommGroup MovIn] [NormedSpace ℝ MovIn]
    [NormedAddCommGroup MovOut] [NormedSpace ℝ MovOut]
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
    (bandData :
      let band := fun (A : StreamPencil VK.E₁) (s : ℂ) (d₀ e₀ f₀ : ℝ) =>
        (A.U 0 ≠ 0 ∧ A.Z 0 ≠ 0 ∧
        ‖VK.ι (rotKappa 1) (A.U 0)‖ ≤ chainWeightU ∧ ‖VK.ι (rotKappa 1) (A.Z 0)‖ ≤ chainWeightZ ∧
        ∀ t ∈ closedBall (0:ℂ) 1,
          (∃ (n : ℕ) (B : VK.E₁ →L[ℂ] VK.E₁) (Λ : VK.E₁ →L[ℂ] EuclideanSpace ℂ (Fin n))
               (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : VK.E₁ →L[ℂ] Stress) (g m : VK.E₁ → ℝ) (d : ℂ),
            (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
            (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta 1 : ℂ) * Complex.I ∧
            (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
              ((5404319552844595/18014398509481984:ℝ)-rotGamma 1)*‖w‖^2 ≤
                (d * (inner ℂ w (A.op t w) + z)).re + ‖Λ w‖^2) ∧
            (∀ x y, ‖inner ℂ y ((A.op t - B) x)‖ ≤
              0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
              (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
            (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
               (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
               (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
               (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → VK.E₁)
               (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
              (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
              (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
                ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
                ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
              (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
                  ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
          ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i‖ ≤ d₀ ∧
          ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 1 i‖ ≤ e₀ ∧
          ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
            ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i)‖ ≤ f₀)
      (∀ l ∈ J, ∀ᶠ x in 𝓝 l, band (trialPencil TA W x) (scaled x) chainDReal chainEReal chainFReal) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014),
        band (trialFrozen TA Wf l z) ((z - (LC:ℂ)) / (H0:ℂ)) chainDFrozen chainEFrozen chainFFrozen))
    (blocks : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (Vv : Jet ℂ → VK.E₁) (Yo : Jet ℂ → HS 1) (Q : HS 1 →L[ℂ] HS 1),
        (∀ x, VK.gradOp (rotKappa 1) x + pencilValue l t • VK.massOp (rotKappa 1) x + (l : ℂ) • W l x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ Vv v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) (VK.gradOp (rotKappa 1)) (VK.massOp (rotKappa 1)) (W l) Vv Yo Q)) ∧
        (∃ (n : ℕ) (B : HS 1 →L[ℂ] HS 1) (Λ : HS 1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : HS 1 →L[ℂ] Stress) (g m : HS 1 → ℝ) (d : ℂ),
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
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HS 1)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))))
    (variation : ∀ l ∈ J,
      ContDiffAt ℝ 1 W l ∧ (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (Wf l) z) ∧
      let A := trialPencil TA W l
      let t := selected A.scalar
      let Wm := movement (trialPencil TA W) (trialFrozen TA Wf) l
      binder_type% data in (move_pair (G := MovIn) (H := MovOut)
        Wm (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920))
    (remainders : binder_type% remainders in (CW₁P))
    (scaleP : binder_type% scaleP in (CW₁P remainders))
    (scaleZ : binder_type% scaleZ in (CW₁P remainders scaleP))
    (patch : binder_type% patch in (CW₁P remainders scaleP scaleZ))
    (speed : binder_type% speed in (CW₁P remainders scaleP scaleZ patch))
    (galdi : binder_type% galdi in (CW₁P remainders scaleP scaleZ patch speed))
    (U : binder_type% U in (CW₁P remainders scaleP scaleZ patch speed galdi))
    (low : binder_type% low in (CW₁P remainders scaleP scaleZ patch speed galdi U))
    (rotated : binder_type% rotated in (CW₁P remainders scaleP scaleZ patch speed galdi U low))
    (Af : binder_type% A in (CW₁P remainders scaleP scaleZ patch speed galdi U low rotated))
    (Bf : binder_type% B in (CW₁P remainders scaleP scaleZ patch speed galdi U low rotated Af))
    (Cf : binder_type% C in (CW₁P remainders scaleP scaleZ patch speed galdi U low rotated Af Bf))
    (Hf : binder_type% H in (CW₁P remainders scaleP scaleZ patch speed galdi U low rotated Af Bf Cf))
    (hMassCell : 1.803 ^ 2 < Compression.cellMassSum (Compression.massVec CA) ∧
      Compression.cellMassSum (Compression.massVec CA) < 1.804 ^ 2)
    (means : binder_type% means in (CW₂P))
    (second : binder_type% second in (CW₂P means))
    (periodFredholm : binder_type% periodFredholm in (CW₂P means second))
    (reduction : binder_type% reduction in (CW₂P means second periodFredholm)) :
    CylinderWake :=
  cylinder_wake_concrete_shape TA CA W Wf (hWfOf o F raw outside W Wf hW hWf') hChain o F raw outside e image
    difference lift T₀ kernel hJet hCell (bandData_full TA W Wf bandData) blocks variation remainders scaleP scaleZ patch speed galdi U low
    rotated Af Bf Cf Hf hMassCell means second periodFredholm reduction

#print axioms cylinder_wake_concrete_blocks


end Karman.Wake
