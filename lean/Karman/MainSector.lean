import Karman.SectorReduction

/-! # Theorem A on the −1 parity sector

`cylinder_wake_sector`: `cylinder_wake` (Main.lean) applied on the −1 eigenspace `odd R` of a unitary
involution `R` of `E`. Every binder of `cylinder_wake` is taken verbatim on `E` (copied from Main.lean)
except `bandData` and `blocks`, which are stated for the sector families
`realS hR realP l = (realP l).compress hR`, `frozenS hR frozenP l z = (frozenP l z).compress hR`,
the sector columns `colS hR V`, `colS hR C₀` (the odd parts) and the embedding `emS em = em ∘ incl`
(SectorTransfer.lean). Added hypotheses: `R ∘ R = id`; the parity data `OddData R` (R commutes with
`L`, `M` and reverses `u`, `z`, `U t`, `Z t`) of `realP l` for `l ∈ I` and of `frozenP l z` for `z`
in the closed disc of radius 0.014 about `l ∈ J`; `R` reverses `V l j` and `C₀ l j`.

`blocks` speaks of its own space `HS₁` (the concrete layer takes the +1 sector of `HSK 1`); `U`, `low`, `rotated`
speak of `HS k` for k ≠ 1. Main is applied with the family `HSm HS HS₁` (`HS₁` in slot 1). -/

noncomputable section
namespace Karman.Wake
open Set Filter Metric MeasureTheory
open scoped Topology Real InnerProduct
open JetData
open Incident
open Sector

/-- The harmonic spaces of Main with slot 1 replaced by `HS₁`. -/
def HSm (HS : ℕ → Type) (HS₁ : Type) : ℕ → Type
  | 0 => HS 0
  | 1 => HS₁
  | n + 2 => HS (n + 2)

section HSmInst
variable {HS : ℕ → Type} {HS₁ : Type}
  [∀ k, NormedAddCommGroup (HS k)] [∀ k, InnerProductSpace ℂ (HS k)] [∀ k, CompleteSpace (HS k)]
  [NormedAddCommGroup HS₁] [InnerProductSpace ℂ HS₁] [CompleteSpace HS₁]

instance hsmNAG : ∀ k, NormedAddCommGroup (HSm HS HS₁ k)
  | 0 => (inferInstance : NormedAddCommGroup (HS 0))
  | 1 => (inferInstance : NormedAddCommGroup HS₁)
  | n + 2 => (inferInstance : NormedAddCommGroup (HS (n + 2)))

instance hsmIPS : ∀ k, InnerProductSpace ℂ (HSm HS HS₁ k)
  | 0 => (inferInstance : InnerProductSpace ℂ (HS 0))
  | 1 => (inferInstance : InnerProductSpace ℂ HS₁)
  | n + 2 => (inferInstance : InnerProductSpace ℂ (HS (n + 2)))

instance hsmCS : ∀ k, CompleteSpace (HSm HS HS₁ k)
  | 0 => (inferInstance : CompleteSpace (HS 0))
  | 1 => (inferInstance : CompleteSpace HS₁)
  | n + 2 => (inferInstance : CompleteSpace (HS (n + 2)))

/-- `U` on the family `HSm`; slot 1 is never read by Main (it uses `U k` for k ≥ 2 only). -/
def Um (U : ∀ k, ℝ → HS k →L[ℂ] HS k) : ∀ k, ℝ → HSm HS HS₁ k →L[ℂ] HSm HS HS₁ k
  | 0 => U 0
  | 1 => fun _ => 0
  | n + 2 => U (n + 2)

end HSmInst

/-- **Theorem A on the −1 sector.** `cylinder_wake` with `bandData` and `blocks` restated on
`odd R`; see the module docstring. -/
theorem cylinder_wake_sector
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E ≃ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (realP : ℝ → StreamPencil E) (frozenP : ℝ → ℂ → StreamPencil E)
    (hChain : JetChainCertified)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (e : ℝ → Near × Outer → ℝ)
    -- Full image and difference inequalities of WakeSteady.lean, before absorption.
    (image : binder_type% image in (wake_identify o F raw outside e))
    (difference : binder_type% difference in (wake_identify o F raw outside e))
    {Ann Rows Bounded : Type} [AddCommGroup Ann] [AddCommGroup Rows] [NormedAddCommGroup Bounded]
    (lift : ∀ l ∈ I, ∀ x ∈ wakeRect o, F l x = x →
        (∀ i, MemLp (correctionGrad l (mirrorFlow l (raw l x)).vel i) 2 (dx.restrict {x | radius x < 1600})) ∧
        Real.sqrt (∫ y, sq (correctionGrad l (mirrorFlow l (raw l x)).vel 0 y) + sq (correctionGrad l (mirrorFlow l (raw l x)).vel 1 y)
          ∂(dx.restrict {y | radius y < 1600})) ≤ e l x ∧
        ∃ (K Ki Ko : Ann →+ Rows) (r : Rows →+ Ann) (P : Rows → Field ℝ)
          (u z c y₀ y₁ obs R f₀ f₁ n₀ n₁ b₁ : Rows) (j : Bounded →+ Ann) (L : Ann → Prop),
          (∀ y, Ki y + Ko y = K y) ∧ z = c + y₀ + y₁ ∧
          c = obs - K (r c) - Ki (r y₁) ∧ y₀ = -(f₀ + n₀ + K (r y₀)) ∧
          y₁ = -(f₁ + b₁ + n₁ + Ko (r y₁)) ∧ R = obs - (f₀ + f₁) ∧
          u = R - (K (r u) + b₁ + (n₀ + n₁)) ∧ Function.Injective j ∧
          (∀ y, L (-r (K y))) ∧ (∀ y, L y → ∃ d, j d = -r (K y)) ∧
          (∀ d, ∃ d', j d' = -r (K (j d)) ∧ ‖d'‖ ≤ 0.770000001 * ‖d‖) ∧
          (∀ᵐ y ∂dx, 1600 < radius y → correction l (mirrorFlow l (raw l x)).vel y = P z y) ∧
          (∀ᵐ y ∂dx, 1600 < radius y → Real.sqrt (sq (P u y)) ≤ 0.35 * outerDist x o))
    {FullNear FullOuter : Type} [MetricSpace FullNear] [CompleteSpace FullNear]
    [MetricSpace FullOuter] [CompleteSpace FullOuter] [Nonempty (FullNear × FullOuter)]
    {Dom Cod : ℝ → Type} [∀ q, NormedAddCommGroup (Dom q)] [∀ q, NormedSpace ℝ (Dom q)]
    [∀ q, NormedAddCommGroup (Cod q)] [∀ q, NormedSpace ℝ (Cod q)]
    [∀ q, CompleteSpace (Dom q)] [∀ q, CompleteSpace (Cod q)]
    {LocalSpace : ℝ → Type} [∀ q, TopologicalSpace (LocalSpace q)]
    (T₀ : ∀ q, ℝ → Dom q →L[ℝ] Cod q)
    (kernel : binder_type% kernel in (chart_solve (FullNear := FullNear) (FullOuter := FullOuter)
      (Dom := Dom) (Cod := Cod) (W := LocalSpace) (wakeFlow o F raw outside) T₀))
    (V C₀ : ℕ → ℕ → E)
    {Feature : Type} [NormedAddCommGroup Feature] [InnerProductSpace ℂ Feature] [CompleteSpace Feature]
    (em : E →ₗᵢ[ℂ] Feature) (rT : ℕ → ℕ → Feature)
    (hJet : JetCertified V em rT)
    (hCompression : ∀ l ≤ 1, ∀ j ∈ [0,1,3], ‖V l j - C₀ l j‖ < nano l j)

    (hodd : ∀ l ∈ I, StreamPencil.OddData R (realP l))
    (hoddF : ∀ l ∈ J, ∀ z ∈ closedBall (l:ℂ) 0.014, StreamPencil.OddData R (frozenP l z))
    (hV : ∀ l j, R (V l j) = -V l j) (hC : ∀ l j, R (C₀ l j) = -C₀ l j)
    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
    {Mass : Type} [NormedAddCommGroup Mass] [InnerProductSpace ℂ Mass]
    (bandData :
      let band := fun (A : StreamPencil ↥(odd R)) (s : ℂ) (d₀ e₀ f₀ : ℝ) =>
        (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
        (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC s t j • colS hR V 0 j) ∧
        (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star s) t j • colS hR V 1 j) ∧
        (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
        ∃ ι : ↥(odd R) →ₗ[ℂ] Mass, (∀ x, ‖ι x‖ ≤ ‖x‖ / massScale) ∧
        (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ)*inner ℂ (ι y) (ι x)) ∧
        ‖ι (A.U 0)‖ ≤ chainWeightU ∧ ‖ι (A.Z 0)‖ ≤ chainWeightZ ∧
        ∀ t ∈ closedBall (0:ℂ) 1,
          (∃ (n : ℕ) (B : ↥(odd R) →L[ℂ] ↥(odd R)) (Λ : ↥(odd R) →L[ℂ] EuclideanSpace ℂ (Fin n))
               (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : ↥(odd R) →L[ℂ] Stress) (g m : ↥(odd R) → ℝ) (d : ℂ),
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
               (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → ↥(odd R))
               (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
              (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
              (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
                ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
                ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
              (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
                  ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
          ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (emS em) rT 0 i‖ ≤ d₀ ∧
          ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (emS em) rT 1 i‖ ≤ e₀ ∧
          ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
            ∑ i ∈ Finset.range 13, monoC s t i • stressRep (emS em) rT 0 i)‖ ≤ f₀)
      (∀ l ∈ J, ∀ᶠ x in 𝓝 l, band (realS hR realP x) (scaled x) chainDReal chainEReal chainFReal) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014),
        band (frozenS hR frozenP l z) ((z - (LC:ℂ)) / (H0:ℂ)) chainDFrozen chainEFrozen chainFFrozen))
    {HS₁ : Type} [NormedAddCommGroup HS₁] [InnerProductSpace ℂ HS₁] [CompleteSpace HS₁]
    (blocks : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (K N W : ↥(odd R) →L[ℂ] ↥(odd R)) (V : Jet ℂ → ↥(odd R)) (Yo : Jet ℂ → HS₁) (Q : HS₁ →L[ℂ] HS₁),
        (realS hR realP l).L = ((LC : ℂ) / l) • K + (NU + SLOPE * ((l : ℂ) - LC)) • N + (LC : ℂ) • W ∧
        (realS hR realP l).M = (T0 : ℂ) • N ∧
        (∀ x, K x + pencilValue l t • N x + (l : ℂ) • W x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ V v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) K N W V Yo Q)) ∧
        (∃ (n : ℕ) (B : HS₁ →L[ℂ] HS₁) (Λ : HS₁ →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : HS₁ →L[ℂ] Stress) (g m : HS₁ → ℝ) (d : ℂ),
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
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HS₁)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))))
    {MovIn MovOut : Type} [NormedAddCommGroup MovIn] [NormedSpace ℝ MovIn]
    [NormedAddCommGroup MovOut] [NormedSpace ℝ MovOut]
    (variation : ∀ l ∈ J,
      frozenP l l = realP l ∧ ContDiffAt ℝ 1 (fun s => (realP s).L) l ∧
      (∀ s, (realP s).M = (realP l).M) ∧
      (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (fun s => (frozenP l s).L) z) ∧
      (∀ s, (frozenP l s).M = (realP l).M) ∧
      let A := realP l
      let t := selected A.scalar
      let W := movement realP frozenP l
      binder_type% data in (move_pair (G := MovIn) (H := MovOut)
        W (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920))
    (remainders : ∀ l ∈ J, ∀ z ∈ closedBall (l:ℂ) 0.014,
        let A := frozenP l z
        let s := (z - (LC:ℂ)) / (H0:ℂ)
        ∀ S G : ℝ, ‖s‖ ≤ S → S ≤ 0.6251 →
        (G = 0.00000001437 ∨ (l ∈ Icc 23.463916 23.464021 ∧ G = tightG)) →
        ∀ D ≤ (1:ℝ), ∀ t : ℂ, ‖t‖ ≤ D →
        let L := A.op t
        let U := A.U t
        let Z := A.Z (star t)
        let h := z - (LC:ℂ)
        (∃ (K : E →L[ℂ] E) (a b c : E), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
          L U - ∑ i ∈ Finset.range 13, monoC s t i • stressRep em rT 0 i = a + b + c +
            ((LC:ℂ) / ((LC:ℂ) + h) - (1 - h/(LC:ℂ) + (h/(LC:ℂ))^2)) • K U ∧
          ‖a‖ ≤ LC * G * weight 0 ∧ ‖b‖ ≤ outer * weight 6 ∧ ‖c‖ ≤ nonlinear S * weight 4 ∧
          ‖inner ℂ Z a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ Z b‖ ≤ outer * weight 8 ∧
          ‖inner ℂ Z c‖ ≤ nonlinear S * weight 3) ∧
        (∃ (K : E →L[ℂ] E) (a b c : E), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
          ContinuousLinearMap.adjoint L Z -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep em rT 1 i = a + b + c +
            ((LC:ℂ) / ((LC:ℂ) + star h) - (1 - star h/(LC:ℂ) + (star h/(LC:ℂ))^2)) • K Z ∧
          ‖a‖ ≤ LC * G * weight 1/0.186 ∧ ‖b‖ ≤ outer * weight 7/0.186 ∧
          ‖c‖ ≤ nonlinear S * ‖Z‖/0.186 ∧
          ‖inner ℂ U a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ U b‖ ≤ outer * weight 8 ∧
          ‖inner ℂ U c‖ ≤ nonlinear S * weight 3))
    (scaleP scaleZ : ℝ → ℂ)
    (patch : ∀ l ∈ Ioo (23.463916 : ℝ) 23.464021, (tracked (movingScalar realP) l).re = 0 →
      ∀ (p : Patch) (k : ℕ) (S T : ℝ),
      let A := realP l
      let t := selected A.scalar
      ‖t‖ ≤ T →
      ((k = 1 ∧ p = verifiedPatchW ∧ S = 0.028 ∧ T = 0.00402) ∨
       (l ∈ Ioo 23.4639607 23.4639762 ∧ S = 0.026 ∧ T = 0.000597 ∧
       ((k = 0 ∧ p = verifiedPatchU) ∨ (k = 1 ∧ p = verifiedPatchZ)))) →
      let L := if k = 0 then A.op t else ContinuousLinearMap.adjoint (A.op t)
      let s : ℂ := scaled l
      let t' := if k = 0 then t else star t
      ∃ (κ : ℂ) (v r : ℕ → E) (e c m f j : E),
        (∀ i, i < 6 → ‖v i‖ ≤ p.trialNorm i) ∧
        (∀ i ∈ Finset.range 13, ‖r i‖ ≤ p.stressNorm i) ∧
        ‖κ • (v 0 + (pairS:ℂ) • v 1 + (pairS:ℂ)^2 • v 3) - compTrial (C₀ k)‖ ≤ p.distance ∧
        ‖κ‖ ≤ p.scale ∧ ‖e‖ ≤ p.diff ∧
        L (Patch.vector v s t' e) =
          (c + m + ∑ i ∈ (Finset.range 13).erase 0, monoC s t' i • r i) + f + j ∧
        ‖c‖ ≤ p.constantStress ∧ ‖m‖ ≤ p.extra S T ∧ ‖f‖ ≤ p.flow ∧ ‖j‖ ≤ p.join ∧
        (S = 0.026 → inner ℂ (if k = 0 then A.u else A.z)
          (κ • Patch.vector v s t' e - (if k = 0 then modeP (realP l) (scaleP l) else modeZ (realP l) (scaleZ l))) = 0))
    (speed : ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar realP)) l w → ‖selected (realP l).scalar‖ < 0.000597 →
      (let A := realP l
       let t := selected A.scalar
       let W := movement realP frozenP l
       binder_type% data in (move_pair (G := MovIn) (H := MovOut)
         W (A.U t) (A.Z (star t)) chainSw 0.00000684 0.000466)))
    (galdi : ∀ D : Set Point, ExteriorDomain D → ∀ q, admissible q →
      ∀ l : ℝ, 0 < l → ∀ u : Jet ℝ, Exterior.X D q u →
      (Exterior.imaginarySpectrum D l u).Countable ∧
      (∀ z ∈ Exterior.imaginarySpectrum D l u,
        (∃ v, Exterior.Shifted D l u z v 0 ∧ ¬ v.u =ᵐ[Exterior.dx D] 0) ∧
        (∀ᶠ y in 𝓝[≠] z, y ∉ Exterior.spectrum D l u) ∧
        FiniteDimensional ℂ (Exterior.algebraicSpace D l u z)) ∧
      (∀ z : ℂ, AccPt z (Filter.principal (Exterior.imaginarySpectrum D l u)) → z = 0))

    {HS : ℕ → Type}
    [∀ k, NormedAddCommGroup (HS k)] [∀ k, InnerProductSpace ℂ (HS k)] [∀ k, CompleteSpace (HS k)]
    (U : ∀ k, ℝ → HS k →L[ℂ] HS k)
    (low : ∀ l ∈ Ioo 23.4639607 23.4639762, (tracked (movingScalar realP) l).re = 0 →
      |LC / l * (tracked (movingScalar realP) l).im - 8.5561| < 0.00251 →
      ∀ k : ℕ, 2 ≤ k → k < 12 →
      let z := tracked (movingScalar realP) l
      let L := U k l
      ∃ (n : ℕ) (B : HS k →L[ℂ] HS k) (Λ : HS k →L[ℂ] EuclideanSpace ℂ (Fin n))
        (P : HS k →L[ℂ] Stress) (g m : HS k → ℝ) (d : ℂ) (r ω : ℝ),
        0.1868 * k ≤ r ∧ |(k : ℝ) * 8.5561 - ω| ≤ 0.000001 * k ∧
        (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / r) ∧
        (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta k : ℂ) * Complex.I ∧
        (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.0000002*64.75 * ‖w‖^2 ∧
          ((5404319552844595/18014398509481984:ℝ)-rotGamma k)*‖w‖^2 ≤
            (d * (inner ℂ w (L w) + z)).re + ‖Λ w‖^2) ∧
        (∀ x y, ‖inner ℂ y ((L - B) x)‖ ≤
          |l - LC| / l * g x * g y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
          (0.32 * |l - LC| + LC * 0.000002) * m x * g y +
            |(k : ℝ) * (LC / l * z.im) - ω| * m x * m y) ∧
        (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
           (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HS k)
           (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
          (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
          (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
            ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
            ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
          (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper k true) (rotUpper k false)-e : ℝ) •
              ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)) ∧
        (∀ v, Shifted l (wakeFlow o F raw outside l).vel (k * z) v 0 → ∃ x, L x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)))
    (rotated : ∀ l ∈ Ioo 23.4639607 23.4639762, (tracked (movingScalar realP) l).re = 0 →
      |LC / l * (tracked (movingScalar realP) l).im - 8.5561| < 0.00251 →
      ∃ (V : Jet ℂ → HS 12) (n : ℕ) (Λ : HS 12 →L[ℂ] EuclideanSpace ℂ (Fin n))
          (P : HS 12 →L[ℂ] Stress), (∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0) ∧
        (∃ C : ℝ, ∀ v, Z v → lpNorm v.u 2 dx ≤ C * ‖V v‖) ∧ (∀ v, ‖P v‖ ≤ ‖v‖) ∧
        (∀ v, Z v → ∃ r : ℝ, r ≤ 1.014*(LC*0.0000002*31)*‖V v‖^2 ∧
          ((8106479329266893/18014398509481984:ℝ) - rotGamma 12)*‖V v‖^2 ≤
            highForm l (wakeFlow o F raw outside l).vel (tracked (movingScalar realP) l) (rotDelta 12) 12 v + ‖Λ (V v)‖^2 + r) ∧
        (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
           (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
          (∀ x y w, inner ℂ x (Λ w) = inner ℂ (T x y) (P w)) ∧
          (∀ x y, ‖T x y‖^2 ≤
            ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
          (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper 12 true) (rotUpper 12 false)-e : ℝ) •
              ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)))
    (A B C H : ℝ → ℂ)
    (hMass : 1.803^2 < modeNorm (realP LC) (C₀ 0 0) ^ 2 ∧ modeNorm (realP LC) (C₀ 0 0) ^ 2 < 1.804^2)
    {Inner : Type} [NormedAddCommGroup Inner] [NormedSpace ℝ Inner]
    {Plane : Type} [NormedAddCommGroup Plane] [InnerProductSpace ℝ Plane]
    {Mean Boundary Flux : Type} [AddCommGroup Mean] [Module ℝ Mean]
    [NormedAddCommGroup Boundary] [NormedSpace ℝ Boundary]
    [NormedAddCommGroup Flux] [NormedSpace ℝ Flux]
    (means : ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar realP)) l w →
      ∃ (x₀ x a c : Inner) (M₀ M : ℝ) (plane : Flux),
      (binder_type% means in (cylinder_means (Mean := Mean) (Boundary := Boundary)
        (A l) (B l) (C l) meanRho0 meanRw0 meanOc0 meanNMean meanMMean meanRho1 meanOc1 phaseReal phaseImag (mean_premises.1) (mean_premises.2.1)
        (mean_premises.2.2.1) (mean_premises.2.2.2.2.2.1) meanMp meanMz (mean_premises.2.2.2.2.2.2) x₀ x a c M₀ M plane)) ∧
      (∃ (D₀ B₀ A₁ G₁ : ℝ) (δ : Point → ℝ),
        D₀ ≤ 1 / (1 - 0.77 * (1 + 0.000142)) * (0.000142*M) ∧
        B₀ ≤ 0.00169*M + 0.06252*D₀ + meanRho1 + 2*23.49*1.631^2*1600*0.0000000042*‖x‖ ∧
        ‖x‖ ≤ 2*B₀ + 0.00085*M + 0.02842*D₀ ∧
        M ≤ 1 / (1 - 0.77 * (1 + 0.000142)) * (24.25*B₀ + 0.03*M + 0.9*D₀ +
          meanOc1 + 2*23.49*1.631*40*805.6*0.0000000042*‖x‖) ∧
        -- Full explicit data argument of cylinder_incident, CylinderIncident.lean,
        -- including IncMultipliers.estimates, IncFourierPrice.parts and IncDualRows.ops.
        (binder_type% data in (cylinder_incident (Plane := Plane) a c ‖plane‖ l
          ‖modeP (realP l) (scaleP l) - compTrial (C₀ 0)‖ A₁ G₁ δ)) ∧
        (binder_type% data in (cylinder_changed (B l) (x + (a-c)) M phaseReal phaseImag A₁ G₁ δ))) ∧
      (binder_type% data in (cylinder_output (Mean := Mean) (Boundary := Boundary)
        (A l) (B l) (C l) x₀ (x + (a-c)) M₀ M plane meanMp meanMz)))
    (second : ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar realP)) l w →
      let P := compTrial (C₀ 0)
      let Z := compTrial (C₀ 1)
      let x := modeP (realP l) (scaleP l) - P
      let y := modeZ (realP l) (scaleZ l) - Z
      binder_type% second in (cylinder_second (G := Stress) l w P Z x y (H l) (U 2 l)
        verifiedProducts verifiedDouble))
    {State Target : ℝ → Type}
    [∀ q, NormedAddCommGroup (State q)] [∀ q, NormedSpace ℝ (State q)] [∀ q, CompleteSpace (State q)]
    [∀ q, NormedAddCommGroup (Target q)] [∀ q, NormedSpace ℝ (Target q)] [∀ q, CompleteSpace (Target q)]
    (periodFredholm : binder_type% periodFredholm in galdi_oscillatory)
    {Xw : Type} [NormedAddCommGroup Xw] [NormedSpace ℝ Xw] [CompleteSpace Xw]
    (reduction : ∀ l w, Crossing (wakeFlow o F raw outside) (tracked (movingScalar realP)) l w → ∀ q, admissible q →
      let v := modeP (realP l) (scaleP l)
      let z := modeZ (realP l) (scaleZ l)
      binder_type% data in (phase_join (b := wakeFlow o F raw outside)
        (μ := tracked (movingScalar realP)) (l := l) (w := w) (q := q) (p := modeNorm (realP l) v)
        (L := realP l) (v₀ := v) (z₀ := z)
        (A := A l) (B := B l) (C := C l) (H := H l) (D := modeD (realP l) v z)
        (X := State q) (F := Target q) (Xw := Xw) (T₀ := T₀ q l))) :
    CylinderWake := by
  have hdiff : ∀ l ∈ J, DifferentiableAt ℝ (fun s => (realP s).L) l ∧
      DifferentiableAt ℂ (fun z => (frozenP l z).L) (l : ℂ) := fun l hl =>
    ⟨(variation l hl).2.1.differentiableAt one_ne_zero,
      ((variation l hl).2.2.2.1 l (mem_closedBall_self (by norm_num))).differentiableAt one_ne_zero⟩
  have hIoo : ∀ l ∈ Ioo (23.4639607 : ℝ) 23.4639762, l ∈ I := fun l hl =>
    J_sub_I ⟨by linarith [hl.1], by linarith [hl.2]⟩
  exact cylinder_wake (E := ↥(odd R)) (HS := HSm HS HS₁) (realS hR realP) (frozenS hR frozenP) hChain o F raw
    outside e image difference lift T₀ kernel (colS hR V) (colS hR C₀) (emS em) rT
    (hJet_sector hR hV hJet) (hCompression_sector hR hCompression) bandData blocks
    (variation_sector hR hodd variation) (remainders_sector hR hoddF remainders) scaleP scaleZ
    (patch_sector hR hodd hC scaleP scaleZ patch) (speed_sector hR hodd hdiff speed) galdi (Um U)
    (by
      intro l hl
      rw [tracked_realS hR hodd (hIoo l hl)]
      intro h1 h2 k hk2 hk12
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      exact low l hl h1 h2 (n + 2) hk2 hk12)
    (by
      intro l hl
      rw [tracked_realS hR hodd (hIoo l hl)]
      exact rotated l hl)
    A B C H (hMass_sector hR hC hMass)
    (by
      intro l w hc
      rw [norm_modeP_sub hR (hodd l (J_sub_I hc.2.1)) hC]
      exact means l w ((crossing_realS hR hodd).1 hc))
    (by
      intro l w hc
      have hc' := (crossing_realS hR hodd).1 hc
      have hO := hodd l (J_sub_I hc'.2.1)
      have h := second l w hc'
      dsimp only at h
      rw [← coe_compTrial_colS hR hC 0, ← coe_compTrial_colS hR hC 1, ← modeP_realS hR hO,
        ← modeZ_realS hR hO, ← Submodule.coe_sub, ← Submodule.coe_sub] at h
      exact second_pullback (odd R).subtypeₗᵢ l w _ _ _ _ (H l) (Um U 2 l) verifiedProducts
        verifiedDouble h)
    periodFredholm
    (by
      intro l w hc q hq
      have hc' := (crossing_realS hR hodd).1 hc
      have hl : l ∈ J := hc'.2.1
      have hO := hodd l (J_sub_I hl)
      have h := reduction l w hc' q hq
      dsimp only at h ⊢
      rw [modeNorm_realS, modeD_realS, modeP_realS hR hO, modeZ_realS hR hO]
      exact phase_join_sector hR hO (modeP_realS hR hO _) (modeZ_realS hR hO _)
        (tracked_realS_nhds hR hodd hl) h)

#print axioms cylinder_wake_sector

end Karman.Wake
