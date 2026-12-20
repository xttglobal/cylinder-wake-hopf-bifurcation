import Karman.ModeAnchor
import Karman.CylinderBands
import Karman.CylinderSecond
import Karman.CylinderMeans
import Karman.CylinderHarmonics
import Karman.JetRest
import Karman.AgreeBoot
import Karman.OddMode
import Karman.OddJoint
import Karman.SpeedAll
import Karman.VariationAll
import Karman.StreamBand
import Karman.StreamCompare
import Karman.SpeedPath
import Karman.StreamMotion
import Karman.StreamGraph
import Karman.JetDual
import Karman.JetPairBound
import Karman.JetProjection
import Karman.PhaseJoin
import Karman.TightCorrected
import Karman.WakeSteady
import Karman.MeanError
import Karman.MeanInner
import Karman.WideJoin
import Karman.WideScalar
import Karman.PatchPrice
import Karman.MeanPrices
import Karman.SecondBridge
import Karman.MeanRotate
import Karman.PairPhase
import Karman.PairCorrect
import Karman.PairFit
import Karman.PairWide
import Karman.JetFitted
import Karman.JetScale
import Karman.TrialAxes
import Karman.CompFit
import Karman.TrialRef
import Karman.ResponseCenter
import Karman.NormalFamily
import Karman.CubicMix
import Karman.HalfKernel
import Karman.WakeBox
import Karman.HarmonicKernel
import Karman.WakeFixed
import Karman.GaldiSpectrum
import Karman.SchurMode
import Karman.JetWindow
import Karman.JetSpeed
import Karman.TightMove
import Karman.MovingPair
import Karman.CauchySpeed
import Karman.Conjugation
import Karman.HarmonicJoin
import Karman.ProjectedFamily
import Karman.FrozenFamily
import Karman.Response
import Karman.Iteration
import Karman.FirstJoint
import Karman.LowJoint
import Karman.HighJoint
import Karman.ShiftBand
import Karman.AllHarmonics
import Karman.BaseSymmetry
import Karman.RotationJoin
import Karman.MassStep
import Karman.PatchProjection

/-! # Theorem A on the circular cylinder

The geometric and functional definitions are in Statement.lean.
All open steps are explicit arguments. See ASTRA_STATUS.md.
-/
namespace Karman.Wake
open Set Filter Metric MeasureTheory
open scoped Topology Real InnerProduct
open JetData

/-- Spectral conclusion, including the bounds needed for the periodic problem. -/
theorem cylinder_spectral (b : ℝ → Flow) (steady : SteadyBranch b)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (realP : ℝ → StreamPencil E) (frozenP : ℝ → ℂ → StreamPencil E)
    (hA : 0.0000167 < ‖directLead‖) (hB : 0.0000167 < adjointLead.re)
    (hc : jetRatio 0.106 0.068 ∈ Ioc 0 1 ∧ jetRatio 0.031 (jetRatio 0.106 0.068) < 0.00402)
    (hf : tightRatio 0.028 0.00402 - directResidual 0.028 0.00402 *
       (adjointResidual 0.028 0.00402 / 0.088 - 0.00004018 - 0.00003437) / 0.0000167 < 0.000597)
    (hcDisc : tightRatio 0.2761 0.110 ∈ Ioc 0 1)
    (hcTotal : jetLoss < 0.01139 ∧
      (1 + 0.03901 / LC) * T0 * tightRatio 0.2761 (tightRatio 0.2761 0.110) / 0.01 +
      23.49 * T0 * tightMotion / (0.0000167 * (1 - jetLoss)) < 0.001509)
    (hRadius : pairRadius < 0.000078)
    (hShift : pairMove 0 < 0.00005562 ∧ pairMove 1 < 0.00004018 ∧
      pairTr 0 < 0.000014 ∧ pairTr 1 < 0.000014)
    (hComp : compCost < 0.000282)
    (hLow : ∀ k ≤ 1, 0.98 * 1.00000001 < checkLow k)
    (hDegree : ∀ k ≤ 1, checkV k 2 + checkV k 4 + checkV k 5 < checkLow k * 0.99)
    (hOther : checkOther wideFee < 0.00000037)
    (weightU weightZ cκ dReal eReal fReal dFrozen eFrozen fFrozen : ℝ)
    (hKap : 0.186 * 1.00000001 < cκ)
    (hCol : (refCheck 0 dReal (T0*weightU/cκ) < 0.0128 ∧ refCheck 1 eReal (T0*weightZ/cκ) < 0.0054) ∧
      (refCheck 0 dFrozen (T0*weightU/cκ) < 0.0128 ∧ refCheck 1 eFrozen (T0*weightZ/cκ) < 0.0054))
    (hTotal : (totalCheck 0 dReal < 0.000121 ∧ totalCheck 1 eReal < 0.000189) ∧
      (totalCheck 0 dFrozen < 0.000149 ∧ totalCheck 1 eFrozen < 0.000270))
    (hScalar : fReal * 1.00000001 < 0.00000037 ∧ fFrozen * 1.00000001 < 0.00000079)
    (rotδ rotγ : ℕ → ℝ) (top : ℕ → Bool → ℝ)
    (hFirst : top 1 true < 0.160590 ∧ rotγ 1 < 0.000010 ∧
      1 + (rotδ 1)^2 < (1.00006:ℝ)^2 ∧
      (5404319552844595/18014398509481984:ℝ) - 0.000010 - 1.00006*(LC*0.00000048*92) > 0.2989)
    (hLowGram : ∀ k : ℕ, 2 ≤ k → k < 12 →
      1 + (rotδ k)^2 < (1.0018:ℝ)^2 ∧
      (5404319552844595/18014398509481984:ℝ) - rotγ k - 1.0018*(LC*0.0000002*64.75) > 0.29969 ∧
      ∀ j : Bool, let σ : ℝ := lowSigma k
        top k j < (0.29969 - 1.0018 * σ) /
          (1 + ((σ + 0.00138) / (3602879701896397 / 18014398509481984))^2 +
            (0.0215 / (5404319552844595 / 36028797018963968))^2))
    (κ₁₂ : ℝ)
    (h12 : 8*κ₁₂*31^4 > (66.5:ℝ)^4 ∧ rotδ 12*8.55 > 1.014*0.091*κ₁₂/12 ∧
      ∀ j : Bool, (8106479329266893/18014398509481984:ℝ) - rotγ 12 -
        1.014*(LC*0.0000002*31) - top 12 j > 1.014*0.091)
    (sw : ℕ → ℝ)
    (hWeights : sw 0*1.00000001 < 12.7 ∧ sw 1*1.00000001 < 1.27 ∧ sw 2*1.00000001 < 0.034 ∧
      sw 6*1.00000001 < 3.2e-6 ∧ sw 7*1.00000001 < 9e-6 ∧ sw 8*1.00000001 < 1.1e-12)
    (hOdd : (5404319552844595/18014398509481984:ℝ)-rotγ 1-1.00006*(LC*0.00000048*92) > 0.2989 ∧
      top 1 false < (0.2989 - 1.00006 * 0.046) /
        (1 + ((0.046 + 0.00271) / (3602879701896397 / 18014398509481984))^2 +
           (0.0431 / (5404319552844595 / 36028797018963968))^2))

    (R V C₀ : ℕ → ℕ → E)
    {Feature : Type} [NormedAddCommGroup Feature] [InnerProductSpace ℂ Feature]
    (em : E →ₗᵢ[ℂ] Feature) (rT : ℕ → ℕ → Feature)
    (hRiesz : ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ u, inner ℂ u (R k i) = inner ℂ (em u) (rT k i))
    (hJet : JetCertified V em rT)
    (hNano : ∀ k ≤ 1, ∀ j ∈ [0,1,3], ‖V k j - C₀ k j‖ ≤ nano k j)

    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
    {Mass : Type} [NormedAddCommGroup Mass] [InnerProductSpace ℂ Mass]
    (realData : ∀ l ∈ J, ∀ᶠ x in 𝓝 l, let A := realP x
      (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
      (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC (scaled x) t j • V 0 j) ∧
      (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star (scaled x : ℂ)) t j • V 1 j) ∧
      (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
      ∃ ι : E →ₗ[ℂ] Mass, (∀ x, ‖ι x‖ ≤ ‖x‖ / cκ) ∧
      (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ)*inner ℂ (ι y) (ι x)) ∧
      ‖ι (A.U 0)‖ ≤ weightU ∧ ‖ι (A.Z 0)‖ ≤ weightZ ∧
      ∀ t ∈ closedBall (0:ℂ) 1, let s : ℂ := scaled x
        (∃ (n : ℕ) (B : E →L[ℂ] E) (Λ : E →L[ℂ] EuclideanSpace ℂ (Fin n))
             (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : E →L[ℂ] Stress) (g m : E → ℝ) (d : ℂ),
          (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
          (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotδ 1 : ℂ) * Complex.I ∧
          (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
            ((5404319552844595/18014398509481984:ℝ)-rotγ 1)*‖w‖^2 ≤
              (d * (inner ℂ w (A.op t w) + z)).re + ‖Λ w‖^2) ∧
          (∀ x y, ‖inner ℂ y ((A.op t - B) x)‖ ≤
            0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
            (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
          (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → E)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((top 1 true-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
        ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i‖ ≤ dReal ∧
        ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
          ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • R 1 i‖ ≤ eReal ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
          ∑ i ∈ Finset.range 13, monoC s t i • R 0 i)‖ ≤ fReal))
    (frozenData : ∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014), let A := frozenP l z
      (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
      (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC ((z - (LC:ℂ)) / (H0:ℂ)) t j • V 0 j) ∧
      (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star ((z - (LC:ℂ)) / (H0:ℂ))) t j • V 1 j) ∧
      (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
      ∃ ι : E →ₗ[ℂ] Mass, (∀ x, ‖ι x‖ ≤ ‖x‖ / cκ) ∧
      (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ)*inner ℂ (ι y) (ι x)) ∧
      ‖ι (A.U 0)‖ ≤ weightU ∧ ‖ι (A.Z 0)‖ ≤ weightZ ∧
      ∀ t ∈ closedBall (0:ℂ) 1, let s : ℂ := (z - (LC:ℂ)) / (H0:ℂ)
        (∃ (n : ℕ) (B : E →L[ℂ] E) (Λ : E →L[ℂ] EuclideanSpace ℂ (Fin n))
             (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : E →L[ℂ] Stress) (g m : E → ℝ) (d : ℂ),
          (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
          (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotδ 1 : ℂ) * Complex.I ∧
          (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
            ((5404319552844595/18014398509481984:ℝ)-rotγ 1)*‖w‖^2 ≤
              (d * (inner ℂ w (A.op t w) + z)).re + ‖Λ w‖^2) ∧
          (∀ x y, ‖inner ℂ y ((A.op t - B) x)‖ ≤
            0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
            (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
          (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → E)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((top 1 true-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
        ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i‖ ≤ dFrozen ∧
        ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
          ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • R 1 i‖ ≤ eFrozen ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
          ∑ i ∈ Finset.range 13, monoC s t i • R 0 i)‖ ≤ fFrozen))
    {HS : ℕ → Type}
    [∀ k, NormedAddCommGroup (HS k)] [∀ k, InnerProductSpace ℂ (HS k)] [∀ k, CompleteSpace (HS k)]
    (blocks : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (K N W : E →L[ℂ] E) (V : Jet ℂ → E) (Yo : Jet ℂ → HS 1) (Q : HS 1 →L[ℂ] HS 1),
        (realP l).L = ((LC : ℂ) / l) • K + (NU + SLOPE * ((l : ℂ) - LC)) • N + (LC : ℂ) • W ∧
        (realP l).M = (T0 : ℂ) • N ∧
        (∀ x, K x + pencilValue l t • N x + (l : ℂ) • W x = 0 →
          ∃ v, Shifted l (b l).vel (pencilValue l t) v 0 ∧ V v = x) ∧
        (∀ v w, Z w → Shifted l (b l).vel (pencilValue l t) v w.u →
          K (V v) + pencilValue l t • N (V v) + (l : ℂ) • W (V v) = -N (V w)) ∧
        (∃ v, Z v ∧ v.u = 0 ∧ V v = 0) ∧
        (∀ v, Z v → v.u =ᵐ[dx] 0 → V v = 0) ∧
        (∀ v w, Z v → Z w → ∀ c : ℂ, V w = c • V v → Yo w = c • Yo v → w.u =ᵐ[dx] c • v.u) ∧
        (∀ v, Shifted l (b l).vel (pencilValue l t) v 0 → Q (Yo v) = 0) ∧
        (∃ (n : ℕ) (B : HS 1 →L[ℂ] HS 1) (Λ : HS 1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : HS 1 →L[ℂ] Stress) (g m : HS 1 → ℝ) (d : ℂ),
          (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
          (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotδ 1 : ℂ) * Complex.I ∧
          (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
            ((5404319552844595/18014398509481984:ℝ)-rotγ 1)*‖w‖^2 ≤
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
            (∀ x, 0 ≤ (inner ℂ x (((top 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))))
    (variation : ∀ l ∈ J,
      frozenP l l = realP l ∧ ContDiffAt ℝ 1 (fun s => (realP s).L) l ∧
      (∀ s, (realP s).M = (realP l).M) ∧
      (∀ z ∈ closedBall (l:ℂ) 0.014, ContDiffAt ℂ 1 (fun s => (frozenP l s).L) z) ∧
      (∀ s, (frozenP l s).M = (realP l).M) ∧
      let A := realP l
      let t := selected A.scalar
      let W := movement realP frozenP l
      ((∃ u v : ℂ, inner ℂ (A.Z (star t)) (W (A.U t)) = (LC : ℂ)*(u+v) ∧
          ‖u‖ ≤ sw 2*0.000334 ∧ ‖v‖ ≤ sw 8*0.00920) ∧
        (∀ x, ∃ u v : ℂ, inner ℂ (A.Z (star t)) (W x) = (LC : ℂ)*(u+v) ∧
          ‖u‖ ≤ sw 1*‖x‖/0.186*0.000334 ∧ ‖v‖ ≤ sw 7*‖x‖/0.186*0.00920) ∧
        (∀ y, ∃ u v : ℂ, inner ℂ y (W (A.U t)) = (LC : ℂ)*(u+v) ∧
          ‖u‖ ≤ sw 0*‖y‖*0.000334 ∧ ‖v‖ ≤ sw 6*‖y‖*0.00920) ∧
        (∀ x y, ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ)*(u+v) ∧
          ‖u‖ ≤ 92*‖x‖*‖y‖*0.000334 ∧ ‖v‖ ≤ ‖x‖*‖y‖/0.186*0.00920)))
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
          L U - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i = a + b + c +
            ((LC:ℂ) / ((LC:ℂ) + h) - (1 - h/(LC:ℂ) + (h/(LC:ℂ))^2)) • K U ∧
          ‖a‖ ≤ LC * G * weight 0 ∧ ‖b‖ ≤ outer * weight 6 ∧ ‖c‖ ≤ nonlinear S * weight 4 ∧
          ‖inner ℂ Z a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ Z b‖ ≤ outer * weight 8 ∧
          ‖inner ℂ Z c‖ ≤ nonlinear S * weight 3) ∧
        (∃ (K : E →L[ℂ] E) (a b c : E), (∀ x, ‖K x‖ ≤ ‖x‖) ∧
          ContinuousLinearMap.adjoint L Z -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • R 1 i = a + b + c +
            ((LC:ℂ) / ((LC:ℂ) + star h) - (1 - star h/(LC:ℂ) + (star h/(LC:ℂ))^2)) • K Z ∧
          ‖a‖ ≤ LC * G * weight 1/0.186 ∧ ‖b‖ ≤ outer * weight 7/0.186 ∧
          ‖c‖ ≤ nonlinear S * ‖Z‖/0.186 ∧
          ‖inner ℂ U a‖ ≤ LC * G * weight 2 ∧ ‖inner ℂ U b‖ ≤ outer * weight 8 ∧
          ‖inner ℂ U c‖ ≤ nonlinear S * weight 3))
    (primary dualMode : ℝ → E)
    (pw pu pz : Patch)
    (hWide : pw.price 0.028 0.00402 pairDelta < 0.00003437)
    (hPatch : pu.price 0.026 0.000597 0.000195 < 0.00003467 ∧
      pz.price 0.026 0.000597 0.000195 < 0.00002262)
    (patch : ∀ l ∈ Ioo (23.463916 : ℝ) 23.464021, (tracked (movingScalar realP) l).re = 0 →
      ∀ (p : Patch) (k : ℕ) (S T : ℝ),
      let A := realP l
      let t := selected A.scalar
      ‖t‖ ≤ T →
      ((k = 1 ∧ p = pw ∧ S = 0.028 ∧ T = 0.00402) ∨
       (l ∈ Ioo 23.4639607 23.4639762 ∧ S = 0.026 ∧ T = 0.000597 ∧
       ((k = 0 ∧ p = pu) ∨ (k = 1 ∧ p = pz)))) →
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
          (κ • Patch.vector v s t' e - (if k = 0 then primary l else dualMode l)) = 0))
    (speed : ∀ l w, Crossing b (tracked (movingScalar realP)) l w → ‖selected (realP l).scalar‖ < 0.000597 →
      (let A := realP l
       let t := selected A.scalar
       let W := movement realP frozenP l
       ((∃ u v : ℂ, inner ℂ (A.Z (star t)) (W (A.U t)) = (LC : ℂ)*(u+v) ∧
          ‖u‖ ≤ sw 2*0.00000684 ∧ ‖v‖ ≤ sw 8*0.000466) ∧
        (∀ x, ∃ u v : ℂ, inner ℂ (A.Z (star t)) (W x) = (LC : ℂ)*(u+v) ∧
          ‖u‖ ≤ sw 1*‖x‖/0.186*0.00000684 ∧ ‖v‖ ≤ sw 7*‖x‖/0.186*0.000466) ∧
        (∀ y, ∃ u v : ℂ, inner ℂ y (W (A.U t)) = (LC : ℂ)*(u+v) ∧
          ‖u‖ ≤ sw 0*‖y‖*0.00000684 ∧ ‖v‖ ≤ sw 6*‖y‖*0.000466) ∧
        (∀ x y, ∃ u v : ℂ, inner ℂ y (W x) = (LC : ℂ)*(u+v) ∧
          ‖u‖ ≤ 92*‖x‖*‖y‖*0.00000684 ∧ ‖v‖ ≤ ‖x‖*‖y‖/0.186*0.000466))))
    (galdi : ∀ D : Set Point, ExteriorDomain D → ∀ q, admissible q →
      ∀ l : ℝ, 0 < l → ∀ u : Jet ℝ, Exterior.X D q u →
      (Exterior.imaginarySpectrum D l u).Countable ∧
      (∀ z ∈ Exterior.imaginarySpectrum D l u,
        (∃ v, Exterior.Shifted D l u z v 0 ∧ ¬ v.u =ᵐ[Exterior.dx D] 0) ∧
        (∀ᶠ y in 𝓝[≠] z, y ∉ Exterior.spectrum D l u) ∧
        FiniteDimensional ℂ (Exterior.algebraicSpace D l u z)) ∧
      (∀ z : ℂ, AccPt z (Filter.principal (Exterior.imaginarySpectrum D l u)) → z = 0))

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
        (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotδ k : ℂ) * Complex.I ∧
        (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.0000002*64.75 * ‖w‖^2 ∧
          ((5404319552844595/18014398509481984:ℝ)-rotγ k)*‖w‖^2 ≤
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
          (∀ x, 0 ≤ (inner ℂ x (((max (top k true) (top k false)-e : ℝ) •
              ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)) ∧
        (∀ v, Shifted l (b l).vel (k * z) v 0 → ∃ x, L x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)))
    (rotated : ∀ l ∈ Ioo 23.4639607 23.4639762, (tracked (movingScalar realP) l).re = 0 →
      |LC / l * (tracked (movingScalar realP) l).im - 8.5561| < 0.00251 →
      ∃ (V : Jet ℂ → HS 12) (n : ℕ) (Λ : HS 12 →L[ℂ] EuclideanSpace ℂ (Fin n))
          (P : HS 12 →L[ℂ] Stress), (∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0) ∧
        (∀ v, Z v → V v = 0 → v.u =ᵐ[dx] 0) ∧ (∀ v, ‖P v‖ ≤ ‖v‖) ∧
        (∀ v, Z v → ∃ r : ℝ, r ≤ 1.014*(LC*0.0000002*31)*‖V v‖^2 ∧
          ((8106479329266893/18014398509481984:ℝ) - rotγ 12)*‖V v‖^2 ≤
            highForm l (b l).vel (tracked (movingScalar realP) l) (rotδ 12) 12 v + ‖Λ (V v)‖^2 + r) ∧
        (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
           (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
          (∀ x y w, inner ℂ x (Λ w) = inner ℂ (T x y) (P w)) ∧
          (∀ x y, ‖T x y‖^2 ≤
            ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
          (∀ x, 0 ≤ (inner ℂ x (((max (top 12 true) (top 12 false)-e : ℝ) •
              ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)))
    (D : ℝ → ℂ) (p : ℝ → ℝ)
    (modes : ∀ l w, Crossing b (tracked (movingScalar realP)) l w →
      let A := realP l

      let v := primary l
      let z := dualMode l
      ∃ (ι : E →ₗ[ℂ] Mass),
        D l = inner ℂ (ι z) (ι v) ∧ p l = ‖ι v‖ ∧ (∀ x, ‖ι x‖ ≤ ‖x‖ / 0.186) ∧
        ‖ι (C₀ 0 0)‖ ∈ Ioo 1.803 1.804 ∧
        (∃ a b, v = modeP A a ∧ z = modeZ A b) ∧
        (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ) * inner ℂ (ι y) (ι x)))
    : ∃ l w, Crossing b (tracked (movingScalar realP)) l w ∧
      (deriv (tracked (movingScalar realP)) l).re ∈ Ioo 0.09567 0.09870 ∧
      (deriv (tracked (movingScalar realP)) l).im ∈ Ioo 0.39844 0.40147 ∧
      ‖D l / (⟨0.01336003,0.00066265⟩:ℂ) - 1‖ < 0.00602 ∧
      p l ∈ Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186) ∧
      ‖primary l - compTrial (C₀ 0)‖ ≤ Products.a ∧
      ‖dualMode l - compTrial (C₀ 1)‖ ≤ Products.b ∧
      (∀ x, inner ℂ (dualMode l) ((realP l).op (selected (realP l).scalar) x) = 0) ∧
      (∀ v, 0.0733 * ‖v‖ ≤ ‖U 2 l v‖) ∧ Function.Bijective (U 2 l) := by
  let j := movingScalar realP
  let f := frozenScalar frozenP
  rw [← JetData.tight_corrected] at hf

  let u (l : ℝ) := frozenSelection (f l)
  have hAdj := hB.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  obtain ⟨hw₀,hw₁,hw₂,hw₆,hw₇,hw₈⟩ := hWeights
  obtain ⟨_,_,hR,hV₀,hV₁,hP⟩ := jet_columns R V em rT hRiesz hJet
  have hV (k : ℕ) (hk : k ≤ 1) (i : ℕ) (hi : i ∈ Finset.range 6) :=
    checkV_le k i (norm_nonneg _) (hV₀ k hk i hi)
  have axes (l : ℝ) (hj : l ∈ J) :=
    trial_axes (realP l) V (scaled l) (jet_scale hj).1.self_of_nhds hV₀ hV₁ hLow hDegree
      (realData l hj).self_of_nhds.2.2.1 (realData l hj).self_of_nhds.2.2.2.1
      (realData l hj).self_of_nhds.2.2.2.2.1
  obtain ⟨realTests,frozenTests⟩ := cylinder_bands realP frozenP hLow hDegree hOther
    weightU weightZ cκ dReal eReal fReal dFrozen eFrozen fFrozen hKap hCol hTotal hScalar
    rotδ rotγ top hFirst R V em rT hRiesz hJet realData frozenData
  have fit (l : ℝ) (hj : l ∈ J) (z : ℂ) (hz : z ∈ closedBall (l:ℂ) 0.014)
      (S D G : ℝ) (t : ℂ) (hs : ‖(z - (LC:ℂ)) / (H0:ℂ)‖ ≤ S) (hS : S ≤ 0.6251)
      (hD : D ≤ 1) (ht : ‖t‖ ≤ D)
      (hG : G = 0.00000001437 ∨ (l ∈ Icc 23.463916 23.464021 ∧ G = tightG)) :
      let A := frozenP l z
      let L := A.op t
      let U := A.U t
      let Z := A.Z (star t)
      let s : ℂ := (z - (LC:ℂ)) / (H0:ℂ)
      ‖L U‖ ≤ direct S D G ∧ ‖ContinuousLinearMap.adjoint L Z‖ ≤ JetData.adjoint S D G ∧
      (∀ k ≤ 1, ‖inner ℂ Z (L U) - (pairing k 0 2 + pairing k 2 0) * t‖ ≤
        poly S D k + flow S D G) ∧
      (S = 0.028 → D = 1 → G = 0.00000001437 →
        ‖inner ℂ Z (L U) - pairModel s t‖ ≤ poly S D 0 - pairDiscard + flow S D G) := by
    have hd := ((frozenData l hj).filter_mono (nhds_le_nhdsSet hz)).self_of_nhds
    obtain ⟨⟨K,a₁,b₁,c₁,hK,he,ha,hb,hc₁,hxa,hxb,hxc⟩,K',a₂,b₂,c₂,hK',he',ha',hb',hc₂,hya,hyb,hyc⟩ :=
      remainders l hj z hz S G hs hS hG D hD t ht
    have hH : 0 < H0 := by rw [H0, Rat.cast_pos]; decide +kernel
    have hh : ‖z - (LC:ℂ)‖ ≤ S * H0 := by
      rw [norm_div, Complex.norm_of_nonneg hH.le] at hs
      exact (div_le_iff₀ hH).mp hs
    have hh' : ‖star (z - (LC:ℂ))‖ ≤ S * H0 := (norm_star _).le.trans hh
    have hU := trial_bound hs ht 0 (V 0) (hV 0 (by decide))
    have hZ := trial_bound ((norm_star _).le.trans hs) ((norm_star _).le.trans ht) 1 (V 1) (hV 1 le_rfl)
    rw [← hd.2.2.1 t] at hU
    rw [← hd.2.2.2.1 (star t)] at hZ
    have hf₀ := jet_dual _ S D G hh hS K hK _ _ _ a₁ b₁ c₁ 0 1 (Or.inl ⟨rfl,rfl⟩)
      hU hZ he hxa hxb hxc
    have hf₁ := jet_dual _ S D G hh' hS K' hK' _ _ _ a₂ b₂ c₂ 1 0 (Or.inr ⟨rfl,rfl⟩)
      hZ hU he' hya hyb hyc
    rw [norm_inner_symm] at hf₁
    exact fitted_bounds R V hR hV hP ((frozenP l z).op t) ((frozenP l z).U t)
      ((frozenP l z).Z (star t)) _ t S D G hs ht (hS.trans (by norm_num))
      ⟨hd.2.2.1 t,hd.2.2.2.1 (star t)⟩
      ⟨jet_rest _ S hh hS K hK _ _ a₁ b₁ c₁ _ _ _ he ha hb hc₁,
       jet_rest_adj _ S hh' hS K' hK' _ _ a₂ b₂ c₂ _ _ _ he' ha' hb' hc₂,hf₀,hf₁⟩
  have fitReal (l : ℝ) (hj : l ∈ J) (S D G : ℝ) (t : ℂ) (hs : |scaled l| ≤ S)
      (hS : S ≤ 0.6251) (hD : D ≤ 1) (ht : ‖t‖ ≤ D)
      (hG : G = 0.00000001437 ∨ (l ∈ Icc 23.463916 23.464021 ∧ G = tightG)) :
      let A := realP l
      let L := A.op t
      let U := A.U t
      let Z := A.Z (star t)
      let s : ℂ := scaled l
      ‖L U‖ ≤ direct S D G ∧ ‖ContinuousLinearMap.adjoint L Z‖ ≤ JetData.adjoint S D G ∧
      (∀ k ≤ 1, ‖inner ℂ Z (L U) - (pairing k 0 2 + pairing k 2 0) * t‖ ≤
        poly S D k + flow S D G) ∧
      (S = 0.028 → D = 1 → G = 0.00000001437 →
        ‖inner ℂ Z (L U) - pairModel s t‖ ≤ poly S D 0 - pairDiscard + flow S D G) := by
    have H := fit l hj l (mem_closedBall_self (by norm_num)) S D G t
      (by rw [jet_real, Complex.norm_real, Real.norm_eq_abs]; exact hs) hS hD ht hG
    rw [(variation l hj).1, jet_real] at H
    exact H
  have shifts (l : ℝ) (hj : l ∈ J) (hl : l ∈ Icc 23.463916 23.464021)
      (t : ℂ) (ht : ‖t‖ ≤ 0.00402) :
      let A := realP l
      (‖A.U t - A.U 0‖ ≤ 0.000014 ∧ ‖A.U t - compTrial (C₀ 0)‖ < 0.00005562) ∧
      (‖A.Z (star t) - A.Z 0‖ ≤ 0.000014 ∧ ‖A.Z (star t) - compTrial (C₀ 1)‖ < 0.00004018) := by
    obtain ⟨hs,h₀,hδ⟩ := pair_wide l hl
    obtain ⟨_,_,hU,hZ,_⟩ := (realData l hj).self_of_nhds
    rw [Complex.star_def, Complex.conj_ofReal] at hZ
    exact And.intro
      (pair_fit _ _ hs h₀ ht hδ 0 (V 0) _ _ (fun i hi => hV 0 (by decide) i
        (Finset.mem_range.mpr hi)) (fun z _ => hU z) (comp_fit 0 _ _ (hNano 0 (by decide)))
        hShift.2.2.1 hShift.1)
      (pair_fit _ (star t) hs h₀ ((norm_star _).le.trans ht) hδ 1 (V 1) _ _
        (fun i hi => hV 1 le_rfl i (Finset.mem_range.mpr hi)) (fun z _ => hZ z)
        (comp_fit 1 _ _ (hNano 1 le_rfl)) hShift.2.2.2 hShift.2.1)
  have real_at (l : ℝ) (hl : l ∈ J) := odd_band (realP l) 0.000121 0.000189 0.00000037
    hA (Or.inr ⟨rfl,rfl,rfl⟩) (realTests l hl).self_of_nhds
  have frozen_at (l : ℝ) (hl : l ∈ J) (z : ℂ) (hz : z ∈ closedBall (l:ℂ) 0.014) :=
    stream_band (frozenP l z) 0.000149 0.000270 0.00000079 hA (Or.inl ⟨rfl,rfl,rfl⟩)
      ((frozenTests l hl).filter_mono (nhds_le_nhdsSet hz)).self_of_nhds
  have disc (l : ℝ) (hl : l ∈ J) : ∀ᶠ x in 𝓝 l, DifferentiableOn ℂ (j x) (closedBall 0 1) ∧
       ∀ z ∈ closedBall (0 : ℂ) 1, ‖j x z - directLead*z‖ < 0.068 * ‖directLead‖ := by
    filter_upwards [realTests l hl] with x hx
    have hb := stream_band (realP x) 0.000121 0.000189 0.00000037 hA (Or.inr ⟨rfl,rfl,rfl⟩) hx
    refine ⟨fun t ht => (hb t ht).1.differentiableWithinAt, fun t ht => ?_⟩
    simpa only [j, movingScalar, if_neg (by norm_num : (0.00000037:ℝ) ≠ 0.00000079)] using (hb t ht).2.1
  have root (t : ℝ) (ht : t ∈ J) :=
    jet_root hA (disc t ht).self_of_nhds.1 (disc t ht).self_of_nhds.2
  have mode (l : ℝ) (hl : l ∈ J) : Simple l (b l).vel (tracked j l) := by
    obtain ⟨hr,hz,hd,_⟩ := root l hl
    obtain ⟨K,N,W,V,Yo,Q,hL,hM,hs,hg,h0,hzero,he,hYo,n,B,Λ,P,g,m,d,hP',hg',hm,hg₀,hm₀,hd',
      hc',hΔ,n',X,Y,S,e,v,T,hid,hj',hs'⟩ := blocks l hl (selected (j l)) hr
    have hQ := odd_joint Q B Λ P g m d hP' hg' hm hg₀ hm₀ _ _ _ hd' hFirst.2.2.1
      hOdd.1 hOdd.2 hc' hΔ X Y S e v T hid hj' hs'
    obtain ⟨hs,hgraph,hjordan⟩ := stream_graph (realP l) K N W l (lt_of_lt_of_le (by norm_num) hl.1)
      _ hL hM (b l).vel V hs hg h0
    have ht : selected (j l) ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.mpr (hr.le.trans (by norm_num))
    exact (real_at l hl _ ht).2.2.2.2 hz hd V Yo Q hQ hYo hs hzero hgraph he hjordan
  let dj := motionPair realP frozenP
  have varParts (l : ℝ) (hl : l ∈ J) :=
    stream_compare realP frozenP l hA (realTests l hl) (frozenTests l hl)
      (variation l hl).1 (variation l hl).2.1 (variation l hl).2.2.1
      (variation l hl).2.2.2.1 (variation l hl).2.2.2.2.1
  have center (l : ℝ) (hl : l ∈ J) := stream_center (realP l) 0.000121 0.000189 0.00000037
    (realTests l hl).self_of_nhds (selected (j l)) (mem_closedBall_zero_iff.mpr
      ((root l hl).1.le.trans (by norm_num)))
  have derivative (l : ℝ) (hl : l ∈ J) :
      DifferentiableAt ℝ (tracked j) l ∧ 0.007 < (deriv (tracked j) l).re ∧
      deriv (j l) (selected (j l)) *
        (deriv (tracked j) l - refSpeed l - deriv (frozenError (u l)) (l:ℂ)) =
        -(l:ℂ) / LC * T0 * dj l := by
    obtain ⟨c,hd,he,hu',huD,huB⟩ := varParts l hl
    obtain ⟨_,_,_,_,_,ha₀,ha₁,ha₂,ha₃⟩ := variation l hl
    obtain ⟨h₀,h₁,h₂,h₃⟩ := variation_all _ _ _ _ _ _ _ _ _ hw₀ hw₁ hw₂ hw₆ hw₇ hw₈ ha₀ ha₁ ha₂ ha₃
    have ht := mem_closedBall_zero_iff.mpr ((root l hl).1.le.trans (show (0.068:ℝ) ≤ 1 by norm_num))
    obtain ⟨_,_,_,_,hd₁,hd₂,_⟩ := (realTests l hl).self_of_nhds.2.2.2 _ ht
    have cp := center l hl
    have hb := stream_motion (realP l) (selected (j l)) (movement realP frozenP l)
      (0.000121/0.060) (0.000189/0.060) 0.000334 0.00920 (by norm_num) (by norm_num)
      ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.060)).mpr (by
        rw [mul_comm]; exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (0.060:ℝ) ≤ 0.088)
          (norm_nonneg _)) (cp.2.1.trans hd₁)))
      ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.060)).mpr (by
        rw [mul_comm]; exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (0.060:ℝ) ≤ 0.088)
          (norm_nonneg _)) (cp.2.2.1.trans hd₂))) h₀ h₁ h₂ h₃
    exact speed_path (j := j) hl hA (disc l hl) hd (u l) he hu' huD
      (fun z hz => (huB z hz).1) (moving_coarse hb)
  have initial (t : ℝ) (ht : t ∈ Icc 23.463916 23.464021) :
      ‖selected (j t)‖ < 0.00402 := by
    have hj : t ∈ J := ⟨le_trans (by norm_num) ht.1, le_trans ht.2 (by norm_num)⟩
    have h := root t hj
    refine restrict_jet ht (lt_trans (by norm_num) hA) h.1 h.2.1 hc ?_
    intro S hS D hD hs hu
    obtain ⟨hd,he,hp,_⟩ := fitReal t hj S D 0.00000001437 _ hs hS.2 hD.2 hu (Or.inl rfl)
    exact (real_at t hj _ (mem_closedBall_zero_iff.mpr (hu.trans hD.2))).2.2.2.1
      directLead 0 S D 0.00000001437 hA hd he (hp 0 (by decide))
  obtain ⟨lo, hi⟩ := localize_signs (μ := tracked j) (fun t ht => ⟨_,initial t ht,rfl⟩)
  have patchTest (l : ℝ) (hl : l ∈ Ioo 23.463916 23.464021) (hz : (tracked j l).re = 0)
      (p : Patch) (k : ℕ) (S T d : ℝ) (ht : ‖selected (j l)‖ ≤ T)
      (hp : (k = 1 ∧ p = pw ∧ S = 0.028 ∧ T = 0.00402) ∨
        (l ∈ Ioo 23.4639607 23.4639762 ∧ S = 0.026 ∧ T = 0.000597 ∧
        ((k = 0 ∧ p = pu) ∨ (k = 1 ∧ p = pz))))
      (hs : ‖(scaled l : ℂ)‖ ≤ S ∧ ‖(pairS : ℂ)‖ ≤ S ∧ ‖(scaled l : ℂ) - pairS‖ ≤ d) :
      let A := realP l
      let L := if k = 0 then A.op (selected (j l)) else ContinuousLinearMap.adjoint (A.op (selected (j l)))
      ∃ V' : E, ‖V' - compTrial (C₀ k)‖ + ‖L V'‖ / 0.088 ≤ p.price S T d ∧
        (S = 0.026 → inner ℂ (if k = 0 then A.u else A.z)
          (V' - (if k = 0 then primary l else dualMode l)) = 0) := by
    obtain ⟨κ,v,r,e,c,m,f,g,hv,hr,hw,hk,he,hL,hc,hm,hf,hg,hi⟩ := patch l hl hz p k S T ht hp
    have ht' : ‖if k = 0 then selected (j l) else star (selected (j l))‖ ≤ T := by
      split
      · exact ht
      · exact (norm_star _).le.trans ht
    exact ⟨_,p.price_bound _ _ _ S T d hs.1 hs.2.1 ht' hs.2.2 _ κ v r e c m f g
      hv hr hw hk he hL hc hm hf hg,hi⟩
  have fineBound (t : ℝ) (ht : t ∈ Ioo 23.463916 23.464021) (hz : (tracked j t).re = 0) :=
    correct_jet ht (lt_trans (by norm_num) hAdj) (initial t (Ioo_subset_Icc_self ht))
      hf (fun hs hu => by
        obtain ⟨Z',hZp,_⟩ := patchTest t ht hz pw 1 0.028 0.00402 pairDelta hu.le
          (Or.inl ⟨rfl,rfl,rfl,rfl⟩) (pair_wide t (Ioo_subset_Icc_self ht))
        have hZ' := lt_of_le_of_lt hZp hWide
        let Zs := compTrial (C₀ 1)
        have hj : t ∈ J := ⟨le_trans (by norm_num) ht.1.le, le_trans ht.2.le (by norm_num)⟩
        have hZ := (shifts t hj (Ioo_subset_Icc_self ht) _ hu.le).2.2
        obtain ⟨hd,_,hpair,_⟩ := fitReal t hj 0.028 0.00402 tightG _ hs.le (by norm_num)
          (by norm_num) hu.le (Or.inr ⟨Ioo_subset_Icc_self ht,rfl⟩)
        have hp := hpair 1 le_rfl
        obtain ⟨z,hnull,_,hq⟩ := ((center t hj).2.2.2 (root t hj).2.1).2 Z'
        have hz' : ‖z - Zs‖ < 0.00003437 := by
          refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub z Z' Zs) ?_
          rw [add_comm]
          exact lt_of_le_of_lt (add_le_add le_rfl ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.088)).mpr
            (by rw [mul_comm]; exact hq))) hZ'
        exact ⟨_,_,Zs,z,hnull _,hZ,hz',corrected_pair_bound _ _ _ _ 0.028 0.00402 hAdj hd hp⟩)
  obtain ⟨lower,harmonics⟩ := cylinder_harmonics b steady realP (fun t ht => (root t ht).1)
    rotδ rotγ top hLowGram κ₁₂ h12 galdi U low rotated
  obtain ⟨l,w,hcross⟩ := crossing_of_enclosures (b := b) (μ := tracked j)
    (fun t ht => let h := root t ht
                 let hs := mode t ht
                 ⟨hs, simple_conj hs, (tracked_band ht h.1).1,
                   (derivative t ht).1, (derivative t ht).2.1⟩) lo hi
    (fun t ht hz => localize_zero ht hz (fineBound t ht hz) rfl) harmonics
  have ⟨_,hj,_,hzero,_,_,_,hl,hw,_⟩ := hcross
  have hx := fineBound l ⟨lt_trans (by norm_num) hl.1, lt_trans hl.2 (by norm_num)⟩
    ((hzero l hj).mpr rfl)
  have hwid : l ∈ Icc 23.463916 23.464021 :=
    ⟨le_trans (by norm_num) hl.1.le, le_trans hl.2.le (by norm_num)⟩
  obtain ⟨hscale,_,hsphere⟩ := travel_scale hl
  obtain ⟨ha₀,ha₁,ha₂,ha₃⟩ := speed l w hcross hx
  obtain ⟨h₀,h₁,h₂,h₃⟩ := speed_all _ _ _ _ _ _ _ _ _ hw₀ hw₁ hw₂ hw₆ hw₇ hw₈ ha₀ ha₁ ha₂ ha₃
  have hs' (t : ℂ) (ht : t ∈ closedBall (0:ℂ) 1) :
      ‖j l t - adjointLead * t‖ ≤ tightRatio 0.026 1 * ‖adjointLead‖ := by
    obtain ⟨hd,he,hp,_⟩ := fitReal l hj 0.026 1 tightG t hscale.le (by norm_num) le_rfl
      (mem_closedBall_zero_iff.mp ht) (Or.inr ⟨hwid,rfl⟩)
    exact (real_at l hj t ht).2.2.2.1 adjointLead 1 0.026 1 JetData.tightG hAdj hd he (hp 1 le_rfl)
  obtain ⟨_,_,_,_,huD,huB⟩ := varParts l hj
  obtain ⟨hm₁,hm₂,_⟩ := fitReal l hj 0.026 0.000597 tightG _ hscale.le (by norm_num)
    (by norm_num) hx.le (Or.inr ⟨hwid,rfl⟩)
  have cp := center l hj
  have hm : ‖dj l‖ ≤ LC * tightMotion :=
    stream_motion (realP l) (selected (j l)) (movement realP frozenP l)
      (directResidual 0.026 0.000597 / 0.088) (adjointResidual 0.026 0.000597 / 0.088)
      0.00000684 0.000466 (by norm_num) (by norm_num)
      ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.088)).mpr (by rw [mul_comm]; exact cp.2.1.trans hm₁))
      ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.088)).mpr (by rw [mul_comm]; exact cp.2.2.1.trans hm₂))
      h₀ h₁ h₂ h₃
  have hr0 (z : ℂ) (hz : z ∈ sphere (l:ℂ) 0.01) (r : ℝ) (hr' : r ∈ Ioc (0:ℝ) 1)
      (h : ‖u l z‖ ≤ r) : ‖u l z‖ ≤ tightRatio 0.2761 r := by
    have hzc : z ∈ closedBall (l:ℂ) 0.014 :=
      closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall hz)
    obtain ⟨hd,he,hp,_⟩ := fit l hj z hzc 0.2761 r tightG _ (hsphere z hz)
      (by norm_num) hr'.2 h (Or.inr ⟨hwid,rfl⟩)
    have ht : ‖f l z (u l z) - adjointLead * u l z‖ ≤ tightRatio 0.2761 r * ‖adjointLead‖ :=
      (frozen_at l hj z hzc _ (mem_closedBall_zero_iff.mpr (h.trans hr'.2))).2.2.2.1
        adjointLead 1 0.2761 r JetData.tightG hAdj hd he (hp 1 le_rfl)
    have hu0 : f l z (u l z) = 0 := (huB z hzc).2
    rw [hu0, zero_sub, norm_neg, norm_mul, mul_comm ‖adjointLead‖] at ht
    exact le_of_mul_le_mul_right ht (lt_trans (by norm_num) hAdj)
  have he := tight_move hj hAdj hx (disc l hj).self_of_nhds.1 hs' hm
    (derivative l hj).2.2 hcTotal.1
  obtain ⟨hr',hi'⟩ := tight_speed hl (tight_speed_error (frozenError (u l))
    ((frozen_diff huD).mono (closedBall_subset_closedBall (by norm_num)))
    (frozen_restrict hj hl.2 (fun z hz => (huB z hz).1) hcDisc hr0) he hcTotal.2)
  obtain ⟨ι,hD₀,hp₁,hi,hc,⟨a₀,b₀,hvdef,hzdef⟩,hM⟩ := modes l w hcross
  obtain ⟨hvn,hzn⟩ := mode_scale (realP l) a₀ b₀
    ((real_at l hj _ (mem_closedBall_zero_iff.mpr (hx.le.trans (by norm_num)))).2.2.1 (root l hj).2.1)
  rw [← hvdef] at hvn
  rw [← hzdef] at hzn
  have hh := patchTest l ⟨lt_trans (by norm_num) hl.1, lt_trans hl.2 (by norm_num)⟩
    ((hzero l hj).mpr rfl)
  obtain ⟨U,hpU,hU⟩ := hh pu 0 0.026 0.000597 0.000195 hx.le
    (Or.inr ⟨hl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩) (patch_scale l hl)
  obtain ⟨Z',hpZ,hZ'⟩ := hh pz 1 0.026 0.000597 0.000195 hx.le
    (Or.inr ⟨hl,rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩) (patch_scale l hl)
  have hu' := hU rfl
  have hz' := hZ' rfl
  have h₁' := hpU.trans hPatch.1.le
  have h₂' := hpZ.trans hPatch.2.le
  have ha := (realTests l hj).self_of_nhds
  have ht : ‖selected (j l)‖ < 0.00402 := hx.trans (by norm_num)
  obtain ⟨hu,hz₀,hg,hidx,_⟩ := ha.2.2.2 (selected (j l)) (mem_closedBall_zero_iff.mpr (ht.le.trans (by norm_num)))
  obtain ⟨hv₀,hz₁⟩ := patch_projection _ (realP l).u (realP l).z ha.1 ha.2.1 hu hz₀ hg hidx
    (primary l) (dualMode l) _ _ U Z' hvn hzn hu' hz' h₁' h₂'
  obtain ⟨hD,hp⟩ : ‖D l / (⟨0.01336003,0.00066265⟩:ℂ) - 1‖ < 0.00602 ∧
      p l ∈ Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186) := by
    let v := primary l
    let z := dualMode l
    obtain ⟨hpu,hzw,hpl,hzl,hder⟩ := stream_lines (realP l) 0.000121 0.000189 0.00000037
      ha (selected (j l)) (mem_closedBall_zero_iff.mpr (ht.le.trans (by norm_num))) (root l hj).2.1
    obtain ⟨r,s,x,y,d,f,hU',_,hZ',_⟩ := ha.2.2.1
    obtain ⟨hs₀,h₀,hδ⟩ := pair_wide l hwid
    have hpair := pair_phase (realP l) ι (selected (j l)) (scaled l) hM hder
      (disc l hj).self_of_nhds.1 ht hs₀ h₀ hδ (fun t ht => by
        obtain ⟨hb,hc,hg,hi,_⟩ := ha.2.2.2 t ht
        obtain ⟨hu,hz,_,hpoly⟩ := fitReal l hj 0.028 1 0.00000001437 t
          (scaled_on_inner hwid).le (by norm_num) le_rfl (mem_closedBall_zero_iff.mp ht) (Or.inl rfl)
        exact pair_correct (realP l) (scaled l) t ha.1 ha.2.1 hb hc hg hi hu hz
          (hpoly rfl rfl rfl)) hRadius
    obtain ⟨⟨h₁,hU⟩,h₂,hW⟩ := shifts l hj hwid _ ht.le
    obtain ⟨hu,hy,_⟩ := axes l hj
    have hP₀ := comp_size (V 0) (C₀ 0) (hNano 0 (by decide)) (hV 0 (by decide)) hComp
    rw [hD₀,hp₁]
    exact mode_weight ι hi v z _ _ _ _ _ _ _ _ _ hc hP₀ hv₀ hz₁ hU.le hW.le hu hy h₁ h₂
      (trial_ref (realP l).U (realP l).u _ _ ⟨r,x,y,hU'⟩ hpu)
      (trial_ref (realP l).Z (realP l).z _ _ ⟨s,d,f,hZ'⟩ hzw) (hpl v hvn) (hzl z hzn) hpair
  exact ⟨l,w,hcross,hr',hi',hD,hp,hv₀,hz₁,hzn,lower l hl ((hzero l hj).mpr rfl) 2 le_rfl (by decide)⟩

#print axioms cylinder_spectral
end Karman.Wake

