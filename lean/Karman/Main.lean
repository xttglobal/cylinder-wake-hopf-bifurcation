import Karman.CylinderMass
import Karman.CylinderCompression
import Karman.StressRep
import Karman.GridCols
import Karman.SpectralLift
import Karman.CylinderGram
import Karman.WakeFlow
import Karman.BinderType
import Karman.CylinderIncident
import Karman.CylinderGrid
import Karman.CylinderSpectral
import Karman.RotationData
import Karman.ProductData
import Karman.DoubleRecord
import Karman.PatchData
import Karman.JetChain
import Karman.MeanChain
import Karman.IncChecks
import Karman.RecordChecks
import Karman.PairChecks
import Karman.DiscCheck
import Karman.HfCheck
import Karman.NestedChecks
import Karman.RadiusOther

/-! # Theorem A on the circular cylinder

The geometric and functional definitions are in Statement.lean.
All open steps are explicit arguments. See ASTRA_STATUS.md.
-/
namespace Karman.Wake
open Set Filter Metric MeasureTheory
open scoped Topology Real InnerProduct
open JetData
open Incident

/-- Theorem A, conditional form.

The input galdi is G. P. Galdi, On Bifurcating Time-Periodic Flow of a
Navier-Stokes Liquid past a Cylinder, Arch. Ration. Mech. Anal. 222 (2016),
Proposition 3.3, with the generator of (3.5) as identified by (3.18).
The input periodFredholm is Lemma 3.5 of the same paper on (3.21) for
a general exterior domain. The mean block uses the steady chart derivative T₀.

Certified comparisons cited from `../karman/rigour`:
* hChain (JetChain.lean, JetChainCertified) is every assertion of `jet` in
  ../karman/rigour/certificates/oscillation/proof/chain.py:22–76 on the chain quantities
  defined there from the stored jet words (weights, low/positive degree, A for P and B,
  A²+B² and rest, K, the four rows). hA and hB (chain.py:49) and the former premises hLow,
  hDegree, hCol, hTotal and hScalar are proved from it (jet_chain_lead, jet_chain), with
  the d, e, f witnesses and the mass weights fixed to the program's (chainDReal, …,
  chainWeightU = w[4], chainWeightZ = w[5]).
* The jet words are the literal `JetData.table`, checked against data/jet.hex (digest and
  exact reading) by `#guard` at elaboration; the signs of w[4], w[5] and the former premise
  hWeights (with sw = the program's w) are Lean theorems on it (jet_signs, chain_weights).
* The nested restriction (formerly hc; now NestedChecks.jet_nested on the stored words) is that of
  tools/refine.py, eleventh, with the domain assertion of tools/localize.py, runs/final-assembly.log line 192.
* The corrected ratio (formerly hf; now HfCheck.tight_corrected on the stored words, with the exact
  modulus table of ModulusTable.lean) is that of
  tools/tight.py, crossing, runs/final-tight.log line 1.
* The loss and joint speed test (formerly hcTotal; now NestedChecks.tight_total on the stored words), and the
  intermediate domain (formerly hcDisc; now
  DiscCheck.tight_disc on the stored words) is that of
  tools/tight.py, crossing, runs/final-tight.log line 2.
* The radius test (formerly hRadius; now RadiusOther.pair_radius on the stored words), and the two compressed-trial tests (formerly hShift; now the
  Lean theorem PairChecks.pair_shift on the stored words) are those of
  repo/certificates/oscillation/tools/pairing.py, repo/certificates/short.log line 541.
* The price test (formerly hComp; now PairChecks.pair_comp on the stored words) is that of repo/certificates/oscillation/tools/side.py,
  norm_data, repo/certificates/short.log line 587.
* Lean's grouped-remainder comparison checkOther (formerly hOther) is now RadiusOther.other_premise on
  the stored words, with Lean's outer 1.00000001² (the program asserts rest < 3.7e-7, chain.py:50;
  Lean's bound 3.6457e-7 through the triangle inequality per bin and the exact modulus table).
* The patch records verifiedPatchW, verifiedPatchU, verifiedPatchZ (PatchData.lean) are the
  values of oscillation/tools/patchbound.py:bound in proof/chain.py:patch (Z, initial
  constants) and verified/margins.py:patches (U, Z, tight constants), rounded up. The former
  premises hWide and hPatch are proved there (verified_wide, verified_patch).
* The rotation scalars rotUpper, rotGamma, rotDelta, rotKappa are the exact values of
  ../karman/rigour/certificates/oscillation/proof/sep-*.txt (RotationData.lean, rows
  S1–S3). The former premises hFirst, hLowGram, h12 and hOdd are proved there. That
  rotUpper bounds each reduced Gram form is part of bandData, blocks, low and rotated.
* The mean witnesses meanRho0, meanRw0, meanOc0, meanNMean, meanMMean, meanRho1, meanOc1,
  phaseReal, phaseImag, meanMp, meanMz (MeanChain.lean, note notes/lean/mean-chain.md) are the
  programs' own expressions of the stored rows of ../karman/linear/runs/verified/
  mean-{primal,real,imag}.log as mean-gate.py:21–50 extracts them. The former premises hFixed,
  hSigned, hPrices, hChanged, hTail, hIncA and hIncG are Lean theorems on them (mean_premises).
  That the rows enclose the continuum integrals is the certified traversal, inside means.
* hQuad gives the binary value of the printed quadrature error in
  ../karmanhopf/tools/jetcheck.py with cert2.py, runs/jetC.log:64.
  BLOCKED hGram supplies weight, node and local rounding properties of quad.
* The four rational comparisons on multipliers, interpolation and contraction of
  repo/certificates/linear/tools/incscalar.py:55–94,162,189–198 (formerly hIncH, hIncJ, hIncD,
  hIncK) are Lean theorems (IncChecks.lean: inc_H, inc_J, inc_D, inc_K).
  incP2 and incP4 (CylinderIncident.lean) are now the verified rows mean-real.log:76–77.
* The four assertions of ../karman/rigour/certificates/oscillation/
  tools/doublecheck.py:268–272 (run by proof/double.py:100), record
  proof/test-double.txt:19–24, row R6. verifiedDouble (DoubleRecord.lean) holds the
  post-positive values of runs/doubleC_data.npz (PINS 9849a4fa…); on them the comparison is a
  Lean theorem (RecordChecks.verified_double, formerly hDouble). The ten columns, their norm and approximation properties and
  four dot product allowances occur separately in second (BLOCKED).
* `radius < 1.16097e-7` (formerly hOverlap; RecordChecks.verified_overlap, a Lean theorem) is ../karman/rigour/certificates/oscillation/
  proof/modes.py:143–144 (overlap.bound), record proof/fixed.txt:33, row R6, on the
  eight moments of fixed.txt:19 (verifiedProducts, ProductData.lean). That these
  moments bound the products of the continuum fields is part of `second`.

BLOCKED image and difference, coupled residual estimates for the two solves.
BLOCKED lift, derivative and convolution estimates for the projected wake correction.
BLOCKED kernel, weak steady testing, chart identities and bounds, compact restriction with
a small tail, and dense forcing, index and forced map estimates on the convex chart.
* hMass is the directed enclosure of the squared mass of the exact compressed
  reference trial tested against 1.803² and 1.804² in
  ../karman/rigour/certificates/oscillation/proof/modes.py:110–114 (fb00dd7),
  record proof/fixed.txt:7, ledger R7. It replaces hMassRadius and massTransfer.
* hJet is `compare` of ../karman/rigour/certificates/oscillation/proof/jet.py:47–72,
  record proof/test-jet.txt, ledger J0–J1 (JetColumns.lean). It replaces hStress,
  hTrial, hGram, hQuad and hGrid.
* hCompression is the six comparisons `err < cap nano` of
  ../karman/rigour/certificates/oscillation/proof/modes.py:106–109, record
  proof/fixed.txt:4–6,11–13, ledger R7. The program measures with shift .035,
  at least the mass parameter of E, so its norm dominates the norm of E (to be
  proved when E is concrete). It replaces hShiftMass, hNano and compression.
BLOCKED residual and trial feature errors.
BLOCKED bandData, blocks, variation, remainders, patch and speed (§6),
weak pencil, residual comparisons and graph identification.
BLOCKED low and rotated (§6), weak formulation and parity comparisons.
BLOCKED means (fixed, changed and output terms) and second (§7), the separate field estimates.
BLOCKED reduction (§2), the physical equation in phase coordinates and its Fourier data. -/
theorem cylinder_wake
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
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

    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
    {Mass : Type} [NormedAddCommGroup Mass] [InnerProductSpace ℂ Mass]
    (bandData :
      let band := fun (A : StreamPencil E) (s : ℂ) (d₀ e₀ f₀ : ℝ) =>
        (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
        (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC s t j • V 0 j) ∧
        (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star s) t j • V 1 j) ∧
        (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
        ∃ ι : E →ₗ[ℂ] Mass, (∀ x, ‖ι x‖ ≤ ‖x‖ / massScale) ∧
        (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ)*inner ℂ (ι y) (ι x)) ∧
        ‖ι (A.U 0)‖ ≤ chainWeightU ∧ ‖ι (A.Z 0)‖ ≤ chainWeightZ ∧
        ∀ t ∈ closedBall (0:ℂ) 1,
          (∃ (n : ℕ) (B : E →L[ℂ] E) (Λ : E →L[ℂ] EuclideanSpace ℂ (Fin n))
               (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : E →L[ℂ] Stress) (g m : E → ℝ) (d : ℂ),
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
               (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → E)
               (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
              (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
              (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
                ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
                ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
              (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
                  ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
          ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • stressRep em rT 0 i‖ ≤ d₀ ∧
          ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
            ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep em rT 1 i‖ ≤ e₀ ∧
          ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
            ∑ i ∈ Finset.range 13, monoC s t i • stressRep em rT 0 i)‖ ≤ f₀)
      (∀ l ∈ J, ∀ᶠ x in 𝓝 l, band (realP x) (scaled x) chainDReal chainEReal chainFReal) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014),
        band (frozenP l z) ((z - (LC:ℂ)) / (H0:ℂ)) chainDFrozen chainEFrozen chainFFrozen))
    {HS : ℕ → Type}
    [∀ k, NormedAddCommGroup (HS k)] [∀ k, InnerProductSpace ℂ (HS k)] [∀ k, CompleteSpace (HS k)]
    (blocks : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (K N W : E →L[ℂ] E) (V : Jet ℂ → E) (Yo : Jet ℂ → HS 1) (Q : HS 1 →L[ℂ] HS 1),
        (realP l).L = ((LC : ℂ) / l) • K + (NU + SLOPE * ((l : ℂ) - LC)) • N + (LC : ℂ) • W ∧
        (realP l).M = (T0 : ℂ) • N ∧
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
  obtain ⟨hA, hB⟩ := jet_chain_lead hChain
  obtain ⟨hLow, hDegree, hCol, hTotal, hScalar⟩ := jet_chain (jet_signs V em rT hJet) hChain
  let primary := fun l => modeP (realP l) (scaleP l)
  let dualMode := fun l => modeZ (realP l) (scaleZ l)
  let D := fun l => modeD (realP l) (primary l) (dualMode l)
  let p := fun l => modeNorm (realP l) (primary l)
  let b := wakeFlow o F raw outside
  let v := fun l x => (mirrorFlow l (raw l x)).vel
  let j := movingScalar realP
  obtain ⟨steady,huniform⟩ := wake_steady (FullNear := FullNear) (FullOuter := FullOuter)
    (Dom := Dom) (Cod := Cod) (LocalSpace := LocalSpace) b o F v e image difference
    (fun l _ x _ => mirror_symmetric l (raw l x)) (by
      intro l hl x hx he
      have hv := congrArg Flow.vel (wake_identify o F raw outside e image difference l hl x hx he)
      obtain ⟨hm,hn,K,Ki,Ko,r,P,u,z,c,y₀,y₁,obs,R,f₀,f₁,n₀,n₁,b₁,j,L,
        hs,hz,hc,hy₀,hy₁,hR,hu,hj,h8,hb,hq,hcor,hout⟩ := lift l hl x hx he
      exact ⟨hv,hm,hn,agree_boot K Ki Ko r P u z c y₀ y₁ obs R f₀ f₁ n₀ n₁ b₁
        hs hz hc hy₀ hy₁ hR hu j hj L h8 hb hq hcor hout⟩) T₀ kernel
  have hcpt : ∀ l ≤ 1, ∀ j ∈ [0,1,3], ‖V l j - C₀ l j‖ ≤ nano l j :=
    fun l hl j hj => (hCompression l hl j hj).le
  obtain ⟨l,w,hcross,hr',hi',hD,hp,hv₀,hz₁,hdual,hInv,hBij⟩ :=
    cylinder_spectral b steady realP frozenP
      (hA.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))) hB jet_nested tight_corrected tight_disc tight_total pair_radius pair_shift pair_comp
      hLow hDegree other_premise chainWeightU chainWeightZ massScale chainDReal chainEReal chainFReal chainDFrozen chainEFrozen chainFFrozen
      massScale_gt hCol hTotal hScalar rotDelta rotGamma rotUpper sep_first sep_low (rotKappa 12) sep_twelve chainSw chain_weights sep_odd
      (stressRep em rT) V C₀ em rT
      (fun k _ i _ => stress_rep em rT k i) hJet hcpt bandData.1 bandData.2 (by
        intro l hl t ht
        obtain ⟨K,N,W,V,Yo,Q,hL,hM,hs,hd,hq⟩ := blocks l hl t ht
        obtain ⟨hg,h0,hzero,he,hYo⟩ := spectral_lift l (b l).vel (pencilValue l t) K N W V Yo Q hd
        exact ⟨K,N,W,V,Yo,Q,hL,hM,hs,hg,h0,hzero,he,hYo,hq⟩) (by
        intro l hl
        obtain ⟨ha,hb,hc,hd,he,tight_corrected⟩ := variation l hl
        let A := realP l
        let t := selected A.scalar
        exact ⟨ha,hb,hc,hd,he,move_pair (G := MovIn) (H := MovOut)
          (movement realP frozenP l) (A.U t) (A.Z (star t)) chainSw 0.000334 0.00920 tight_corrected⟩)
      remainders primary dualMode verifiedPatchW verifiedPatchU verifiedPatchZ
        verified_wide verified_patch patch (by
        intro l w hc hr
        let A := realP l
        let t := selected A.scalar
        exact move_pair (G := MovIn) (H := MovOut) (movement realP frozenP l)
          (A.U t) (A.Z (star t)) chainSw 0.00000684 0.000466 (speed l w hc hr)) galdi U low (by
        intro l hl he hν
        obtain ⟨V,n,Λ,P,hne,⟨C,hC⟩,h⟩ := rotated l hl he hν
        exact ⟨V,n,Λ,P,hne,high_embed V C hC,h⟩) D p (by
        intro l w hcross
        have hj := hcross.2.1
        obtain ⟨_,_,_,_,_,ι,hi,hM,_⟩ := (bandData.1 l hj).self_of_nhds
        have hML : (realP LC).M = (realP l).M := (variation l hj).2.2.1 LC
        have hsame : modeNorm (realP l) (C₀ 0 0) = modeNorm (realP LC) (C₀ 0 0) := by
          unfold modeNorm modeD
          rw [hML]
        obtain ⟨hd,hp,hi',hc'⟩ := mode_anchor (realP l) ι (scaleP l) (scaleZ l)
          (C₀ 0 0) massScale (modeNorm (realP LC) (C₀ 0 0) ^ 2) 0 massScale_gt hi hM
          (by simpa using hMass) (by rw [hsame]; simp)
        exact ⟨ι,hd,hp,hi',hc',⟨scaleP l,scaleZ l,rfl,rfl⟩,hM⟩)
  have ⟨_,hj,_,_,_,_,_,hl,hw,_⟩ := hcross
  obtain ⟨x₀,x,a,c,M₀,M,plane,fixed,changed,tail⟩ := means l w hcross
  obtain ⟨hA',hA'',hB',hB'',hC⟩ := cylinder_means (Mean := Mean) (Boundary := Boundary)
    (A l) (B l) (C l) meanRho0 meanRw0 meanOc0 meanNMean meanMMean meanRho1 meanOc1 phaseReal phaseImag (mean_premises.1) (mean_premises.2.1)
        (mean_premises.2.2.1) (mean_premises.2.2.2.2.2.1) meanMp meanMz (mean_premises.2.2.2.2.2.2) x₀ x a c M₀ M plane fixed (by
      obtain ⟨D₀,B₀,A₁,G₁,δ,hd,hb₀,hx,hm,data,rest⟩ := changed
      obtain ⟨ha,hc,hp₀,hA,hA₁,hG,moments⟩ := cylinder_incident (Plane := Plane) a c ‖plane‖ l ‖primary l - compTrial (C₀ 0)‖ A₁ G₁ δ
        (le_trans (by norm_num) hl.1.le) (le_trans hl.2.le (by norm_num)) (norm_nonneg _) hv₀
        inc_H inc_J inc_D inc_K (mean_premises.2.2.2.1) (mean_premises.2.2.2.2.1) data
      exact ⟨D₀,B₀,A₁,G₁,δ,hd,hb₀,hx,hm,ha,hc,hp₀,hA,hA₁,hG,moments,rest⟩) tail
  have hH : ‖1000000 * H l - ⟨-0.05024,-0.167052⟩‖ ≤ 0.1161 := by

    exact cylinder_second (G := Stress) l w (compTrial (C₀ 0)) (compTrial (C₀ 1))
      _ _ (H l) (U 2 l) verifiedProducts verifiedDouble hl hw hj hInv hBij hv₀ hz₁ verified_double
      (verified_overlap.trans (by norm_num)) (second l w hcross)
  obtain ⟨hg,hg'⟩ := response_bounds hl hD hA' hA'' hB' hB'' hC hH
  refine ⟨b,tracked j,l,w,steady,huniform,hcross,hr',hi',onset_st hl hw,?_⟩
  intro q hq
  have hI : l ∈ I := ⟨le_trans (by norm_num) hl.1.le, le_trans hl.2.le (by norm_num)⟩
  have hs := (steady l hI).2.2 q hq
  have hL := (chart_solve (FullNear := FullNear) (FullOuter := FullOuter)
    (Dom := Dom) (Cod := Cod) (W := LocalSpace) b T₀ kernel l hI q hq).1
  exact phase_join (X := State q) (F := Target q) (Xw := Xw) (T₀ := T₀ q l)
    (A := A l) (B := B l) (C := C l) (H := H l) (D := D l)
    (L := realP l) (v₀ := primary l) (z₀ := dualMode l)
    (reduction l w hcross q hq) periodFredholm hq hs.2.1.self_of_nhds.1 hL.2
    rfl hdual hs.1 hcross hs.2.2 hl hw hr' hi' hg hg' hp

#print axioms cylinder_wake
end Karman.Wake

