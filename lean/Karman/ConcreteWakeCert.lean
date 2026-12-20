import Karman.ConcreteWake
import Karman.MoveSlotsCert
import Karman.SpeedCert

/-!
# Theorem A with the six `move_pair` slots from the (b) premise `MoveWeightsCertified`

`cylinder_wake_concrete_blocks` with its `variation` premise replaced by `MoveWeightsCertified TA` (the six slot
weights of `jet.py:weights` on the Lean order streams, a (b) premise) and `steadyDeriv` (the steady branch's
correction g is differentiable in λ with derivative g′, g′(λ) Lipschitz, zero on r = 1, with the C₄ energy bound
and the outer pointwise bound: steady-group outputs, still open). The `speed` premise likewise: `speedDeriv` (the same
field statements at each crossing with .00000684, .000466). Movement spaces are ℂ.
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology Real InnerProduct
open JetData (monoC)


set_option hygiene false in
local notation "CW" => cylinder_wake (E := VK.E₁) (Near := Near) (Outer := Outer) (Ann := Ann)
  (Rows := Rows) (Bounded := Bounded) (FullNear := FullNear) (FullOuter := FullOuter) (Dom := Dom)
  (Cod := Cod) (LocalSpace := LocalSpace) (Feature := VK.Feature) (Stress := Stress) (Mass := VK.Mass)
  (HS := HS) (MovIn := ℂ) (MovOut := ℂ) (Inner := InnerS) (Plane := Plane) (Mean := Mean)
  (Boundary := Boundary) (Flux := Flux) (State := State) (Target := Target) (Xw := Xw)
  (trialPencil TA W) (trialFrozen TA Wf) hChain o F raw outside e

set_option hygiene false in
local notation "CW₁" => CW image difference lift T₀ kernel (trialV TA) (Compressed.C0 CA)
  (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) hJet (Compression.hCompression_of_cellSum TA CA hCell)

set_option hygiene false in
local notation "CW₁P" =>
  CW₁ (bandData_full TA W Wf bandData) (blocks_full TA W o F raw outside blocks)
    (variation_full TA W Wf (hWfOf o F raw outside W Wf hW hWf')
      (variation_of_certified TA W Wf o F raw outside hW hWf' hMove steadyDeriv))

set_option hygiene false in
local notation "SPD" => speed_of_certified TA W Wf o F raw outside hW hWf' hMove speedDeriv

set_option hygiene false in
local notation "CW₂P" => CW₁P remainders scaleP scaleZ patch SPD galdi U low rotated
  Af Bf Cf Hf (Compression.hMass_of_cellMassSum TA CA W hMassCell)

/-- The `variation` premise of `cylinder_wake_concrete_blocks` (movement spaces ℂ) from `MoveWeightsCertified` and
the steady-branch derivative package. -/
theorem variation_of_certified (TA : TrialData.TrialArchive)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l)
    (hWf' : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z)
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
      (∀ x, x ∉ innerSet → g' l x 0 ^ 2 + g' l x 1 ^ 2 ≤ 0.00920 ^ 2)) :
    ∀ l ∈ J,
      ContDiffAt ℝ 1 W l ∧ (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (Wf l) z) ∧
      let A := trialPencil TA W l
      let t := selected A.scalar
      let Wm := movement (trialPencil TA W) (trialFrozen TA Wf) l
      binder_type% data in (move_pair (G := ℂ) (H := ℂ)
        Wm (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920) := by
  subst hW hWf'
  exact MoveW.variation_certified TA hMove (fun s => correction s (wakeFlow o F raw outside s).vel) steadyDeriv

/-- The `speed` premise of `cylinder_wake_concrete_blocks` (movement spaces ℂ) from `MoveWeightsCertified` and the
steady-branch derivative at each crossing (every crossing lies in J). -/
theorem speed_of_certified (TA : TrialData.TrialArchive)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l)
    (hWf' : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z)
    (hMove : MoveW.MoveWeightsCertified TA)
    (speedDeriv : ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar (trialPencil TA W))) l w →
      ∃ g' : Point → Idx → ℝ, Measurable g' ∧ (∃ B, ∀ x k, |g' x k| ≤ B) ∧
        HasDerivAt (fun s => transOpOf (correction s (wakeFlow o F raw outside s).vel)) (transOpOf g') l ∧
        (∃ K : NNReal, LipschitzWith K g') ∧ (∀ x, radius x = 1 → g' x = 0) ∧
        ∫ x in Annulus.annulus 1600, Annulus.gradSq g' x ≤ 0.00000684 ^ 2 ∧
        (∀ x, x ∉ innerSet → g' x 0 ^ 2 + g' x 1 ^ 2 ≤ 0.000466 ^ 2)) :
    ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar (trialPencil TA W))) l w →
      ‖selected (trialPencil TA W l).scalar‖ < 0.000597 →
      (let A := trialPencil TA W l
       let t := selected A.scalar
       let Wm := movement (trialPencil TA W) (trialFrozen TA Wf) l
       binder_type% data in (move_pair (G := ℂ) (H := ℂ)
         Wm (A.U t) (A.Z (star t)) chainSw 0.00000684 0.000466)) := by
  intro l w hc _
  obtain ⟨g', hm, ⟨B, hB⟩, hder, ⟨K, hK⟩, htr, hE, hout⟩ := speedDeriv l w hc
  have hl : l ∈ J := hc.2.1
  subst hW hWf'
  exact MoveW.speed_move_pair TA hMove (fun s => correction s (wakeFlow o F raw outside s).vel) hl g' hm hB hder
    hK htr hE hout

/-- **Theorem A, slots certified.** -/
theorem cylinder_wake_certified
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
    (remainders : binder_type% remainders in (CW₁P))
    (scaleP : binder_type% scaleP in (CW₁P remainders))
    (scaleZ : binder_type% scaleZ in (CW₁P remainders scaleP))
    (patch : binder_type% patch in (CW₁P remainders scaleP scaleZ))
    (speedDeriv : ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar (trialPencil TA W))) l w →
      ∃ g' : Point → Idx → ℝ, Measurable g' ∧ (∃ B, ∀ x k, |g' x k| ≤ B) ∧
        HasDerivAt (fun s => transOpOf (correction s (wakeFlow o F raw outside s).vel)) (transOpOf g') l ∧
        (∃ K : NNReal, LipschitzWith K g') ∧ (∀ x, radius x = 1 → g' x = 0) ∧
        ∫ x in Annulus.annulus 1600, Annulus.gradSq g' x ≤ 0.00000684 ^ 2 ∧
        (∀ x, x ∉ innerSet → g' x 0 ^ 2 + g' x 1 ^ 2 ≤ 0.000466 ^ 2))
    (galdi : binder_type% galdi in (CW₁P remainders scaleP scaleZ patch SPD))
    (U : binder_type% U in (CW₁P remainders scaleP scaleZ patch SPD galdi))
    (low : binder_type% low in (CW₁P remainders scaleP scaleZ patch SPD galdi U))
    (rotated : binder_type% rotated in (CW₁P remainders scaleP scaleZ patch SPD galdi U low))
    (Af : binder_type% A in (CW₁P remainders scaleP scaleZ patch SPD galdi U low rotated))
    (Bf : binder_type% B in (CW₁P remainders scaleP scaleZ patch SPD galdi U low rotated Af))
    (Cf : binder_type% C in (CW₁P remainders scaleP scaleZ patch SPD galdi U low rotated Af Bf))
    (Hf : binder_type% H in (CW₁P remainders scaleP scaleZ patch SPD galdi U low rotated Af Bf Cf))
    (hMassCell : 1.803 ^ 2 < Compression.cellMassSum (Compression.massVec CA) ∧
      Compression.cellMassSum (Compression.massVec CA) < 1.804 ^ 2)
    (means : binder_type% means in (CW₂P))
    (second : binder_type% second in (CW₂P means))
    (periodFredholm : binder_type% periodFredholm in (CW₂P means second))
    (reduction : binder_type% reduction in (CW₂P means second periodFredholm)) :
    CylinderWake :=
  cylinder_wake_concrete_blocks (MovIn := ℂ) (MovOut := ℂ) TA CA W Wf hChain o F raw outside e hW hWf' image difference lift T₀ kernel hJet hCell bandData blocks
    (variation_of_certified TA W Wf o F raw outside hW hWf' hMove steadyDeriv) remainders scaleP scaleZ patch SPD galdi U low rotated Af Bf Cf Hf hMassCell means second periodFredholm reduction

#print axioms cylinder_wake_certified

end Karman.Wake
