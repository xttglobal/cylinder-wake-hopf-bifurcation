import Karman.MainSector
import Karman.SectorFacts
import Karman.ConcreteWake

/-! # The binder `blocks` of `cylinder_wake_sector` for the concrete real pencil

`spectral_lift` (SpectralLift.lean) is written for two parity sectors: `E` the −1 sector of
R = `reflV (rotKappa 1)` (the shedding mode; ψ even in y) and `HS₁` the +1 sector. Here

* `plus1`: the +1 eigenspace of `reflV (kapK 1)` on `Freq.HSK 1` (closed, so complete);
* `blocksS_full`: `blocks` of `cylinder_wake_sector` (R as above, realP = `trialPencil TA W`, HS₁ = `plus1`)
  from its trimmed form, in which K, N, W are the compressions of `gradOp`, `massOp`, `W l` to the −1 sector:
  the two shape conjuncts follow from `realPencil_blocks_shape` by linearity of `compressL`.
-/

noncomputable section
namespace Karman.Wake
namespace BlocksSector
open Set Filter Metric MeasureTheory
open scoped Topology InnerProduct
open Sector

/-- The +1 eigenspace of the reflection on `HSK 1`. -/
def plus1 : Submodule ℂ (Freq.HSK 1) :=
  LinearMap.eqLocus (VK.reflV (Freq.kapK 1)).toLinearEquiv.toLinearMap LinearMap.id

theorem mem_plus1 {x : Freq.HSK 1} : x ∈ plus1 ↔ VK.reflV (Freq.kapK 1) x = x := Iff.rfl

theorem isClosed_plus1 : IsClosed (plus1 : Set (Freq.HSK 1)) :=
  isClosed_eq (VK.reflV (Freq.kapK 1)).continuous continuous_id

instance : CompleteSpace plus1 := isClosed_plus1.completeSpace_coe

/-- The reflection on E₁. -/
abbrev R₁ : VK.E₁ ≃ₗᵢ[ℂ] VK.E₁ := VK.reflV (rotKappa 1)

theorem hR₁ : ∀ x, R₁ (R₁ x) = x := VK.reflV_reflV _

/-- **`blocks` of `cylinder_wake_sector` for the concrete real pencil**, from its form with the compressed
operators. -/
theorem blocksS_full (TA : TrialData.TrialArchive) (Wt : ℝ → VK.E₁ →L[ℂ] VK.E₁)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (blocks : ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (Vv : Jet ℂ → ↥(odd R₁)) (Yo : Jet ℂ → ↥plus1) (Q : ↥plus1 →L[ℂ] ↥plus1),
        (∀ x, compressL hR₁ (VK.gradOp (rotKappa 1)) x +
            pencilValue l t • compressL hR₁ (VK.massOp (rotKappa 1)) x +
            (l : ℂ) • compressL hR₁ (Wt l) x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ Vv v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) (compressL hR₁ (VK.gradOp (rotKappa 1)))
          (compressL hR₁ (VK.massOp (rotKappa 1))) (compressL hR₁ (Wt l)) Vv Yo Q)) ∧
        (∃ (n : ℕ) (B : ↥plus1 →L[ℂ] ↥plus1) (Λ : ↥plus1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : ↥plus1 →L[ℂ] St) (g m : ↥plus1 → ℝ) (d : ℂ),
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
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)))) :
    ∀ l ∈ J, ∀ t : ℂ, ‖t‖ < 0.068 →
      ∃ (K N W : ↥(odd R₁) →L[ℂ] ↥(odd R₁)) (V : Jet ℂ → ↥(odd R₁)) (Yo : Jet ℂ → ↥plus1)
        (Q : ↥plus1 →L[ℂ] ↥plus1),
        (realS hR₁ (trialPencil TA Wt) l).L =
          ((LC : ℂ) / l) • K + (NU + SLOPE * ((l : ℂ) - LC)) • N + (LC : ℂ) • W ∧
        (realS hR₁ (trialPencil TA Wt) l).M = (T0 : ℂ) • N ∧
        (∀ x, K x + pencilValue l t • N x + (l : ℂ) • W x = 0 →
          ∃ v, Shifted l (wakeFlow o F raw outside l).vel (pencilValue l t) v 0 ∧ V v = x) ∧
        (binder_type% data in (spectral_lift l (wakeFlow o F raw outside l).vel
          (pencilValue l t) K N W V Yo Q)) ∧
        (∃ (n : ℕ) (B : ↥plus1 →L[ℂ] ↥plus1) (Λ : ↥plus1 →L[ℂ] EuclideanSpace ℂ (Fin n))
             (P : ↥plus1 →L[ℂ] St) (g m : ↥plus1 → ℝ) (d : ℂ),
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
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, 0 ≤ (inner ℂ x (((rotUpper 1 false-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) := by
  intro l hl t ht
  obtain ⟨Vv, Yo, Q, h3, hd, hq⟩ := blocks l hl t ht
  obtain ⟨hL, hM⟩ := VK.realPencil_blocks_shape (trialV TA) Wt l
  refine ⟨compressL hR₁ (VK.gradOp (rotKappa 1)), compressL hR₁ (VK.massOp (rotKappa 1)),
    compressL hR₁ (Wt l), Vv, Yo, Q, ?_, ?_, h3, hd, hq⟩
  · show compressL hR₁ (trialPencil TA Wt l).L = _
    rw [show (trialPencil TA Wt l).L = (VK.realPencil (trialV TA) Wt l).L from rfl, hL, map_add, map_add,
      map_smul, map_smul, map_smul]
  · show compressL hR₁ (trialPencil TA Wt l).M = _
    rw [show (trialPencil TA Wt l).M = (VK.realPencil (trialV TA) Wt l).M from rfl, hM, map_smul]

#print axioms blocksS_full

end BlocksSector
end Karman.Wake
