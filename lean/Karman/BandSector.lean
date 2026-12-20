import Karman.CentreWire
import Karman.SectorTransfer
import Karman.SectorFacts

/-! # The binder `bandData` of `cylinder_wake_sector` from one centre statement on the shedding sector

`ℛ = reflV (rotKappa 1)` is the reflection (x₁, x₂) ↦ (x₁, −x₂) on E₁, `odd ℛ` its −1 sector, which holds the
trial fields (`SectorFacts.reflV_trialV`). The k = 1 centre certificate holds on that sector only, so the centre
premise is stated there:

* `centreCoreS B`: `centreCore B` (CentreBand.lean) with the space `odd ℛ`, the operator `compressL ℛh B`, the
  seminorms `gSemi`, `mSemi` read through the inclusion `odd ℛ → E₁`, and the reserves cut to .0259, .0074
  (`reserves_k1_cut` shows they still cover the comparison).
* `bandCoreS_op`: `centreSplit A B` and `centreCoreS B` give the per-t clause of `band` for `(A.compress ℛh).op t`
  (`bandCore_of_centre` on the sector: the split compresses, its bounds transfer by `inner_compressL`).
* `bandS_of_E1`: the trial facts of one pencil on E₁ (shape, unit vectors, mass), its split and its three E₁ stress
  bounds give `band` of the compressed pencil (`proj` keeps odd vectors and their norms, `stressRep_emS`,
  `compressL_proj`, `adjoint_compressL`, `inner_proj`).
* `bandDataS_of_centre`: the binder `bandData` of `cylinder_wake_sector` for `R := ℛ`, `realP := trialPencil TA W`,
  `frozenP := trialFrozen TA Wf`, `V := trialV TA`, `em := VK.em (rotKappa 1)`, `rT := Stress.rT TA`,
  `Mass := VK.Mass`, from the hypotheses of `bandCore'_of_centre` (with `centreCoreS` for `centreCore`) and those of
  `bandData_of_rem` (`hJet`, `hChain`, `RemOpen`); `Wf l l = W l` follows from the pins.
-/

noncomputable section
namespace Karman.Wake
namespace BandSector
open Set Filter Metric
open scoped Topology InnerProduct
open JetData (monoC)
open Sector

/-- The shedding reflection on E₁ (notation, so that statements carry `VK.reflV (rotKappa 1)` itself). -/
local notation "ℛ" => VK.reflV (rotKappa 1)
/-- Its involution law. -/
local notation "ℛh" => VK.reflV_reflV (rotKappa 1)

/-- **The centre statement at k = 1 on the shedding sector.** `centreCore` with the space `odd ℛ` and the operator
`compressL ℛh B`; `gSemi`, `mSemi` read through the inclusion; the reserves are cut to .0259 (gradient) and .0074
(mass), below the program's doubles fl(.026), fl(.0075) with which the k = 1 cells certify. -/
def centreCoreS {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St] (B : VK.E₁ →L[ℂ] VK.E₁) : Prop :=
  ∃ (n : ℕ) (Λ : ↥(odd ℛ) →L[ℂ] EuclideanSpace ℂ (Fin n))
       (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : ↥(odd ℛ) →L[ℂ] St),
    (∀ v, ‖P v‖ ≤ ‖v‖) ∧
    (∀ w : ↥(odd ℛ), ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 +
        0.0259 * gSemi (w : VK.E₁) ^ 2 + 0.0074 * mSemi (w : VK.E₁) ^ 2 ≤
        (dRot * inner ℂ w (compressL ℛh B w)).re + ‖Λ w‖ ^ 2) ∧
    (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
       (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → ↥(odd ℛ))
       (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (Λ w) - inner ℂ (compressL ℛh B (v x y)) w = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * mSemi (v x y : VK.E₁))^2 ≤
        ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))

/-- The two reserve inequalities of §14.1 at k = 1 with the cut reserves .0259 and .0074 (θ = .023). -/
lemma reserves_k1_cut :
    ‖dRot‖ * (0.03901 / (LC - 0.03901)) + 0.023 ≤ 0.0259 ∧
    ‖dRot‖ ^ 2 * (0.32 * 0.03901 + LC * 0.0000034) ^ 2 / (4 * 0.023) + ‖dRot‖ * 0.005668 ≤ 0.0074 := by
  have hd := norm_dRot_le
  have hd0 := norm_nonneg dRot
  obtain ⟨h1, h2⟩ := LC_gt
  have hW0 : 0 ≤ 0.32 * 0.03901 + LC * 0.0000034 := by nlinarith
  have hW : 0.32 * 0.03901 + LC * 0.0000034 ≤ 0.32 * 0.03901 + 23.47 * 0.0000034 := by nlinarith
  have hW2 : (0.32 * 0.03901 + LC * 0.0000034) ^ 2 ≤ (0.32 * 0.03901 + 23.47 * 0.0000034) ^ 2 :=
    pow_le_pow_left₀ hW0 hW 2
  have hd2 : ‖dRot‖ ^ 2 ≤ 1.0001 ^ 2 := pow_le_pow_left₀ hd0 hd 2
  constructor
  · have hD0 : 0 ≤ 0.03901 / (LC - 0.03901) := div_nonneg (by norm_num) (by linarith)
    have hD : 0.03901 / (LC - 0.03901) ≤ 0.03901 / (23.46 - 0.03901) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    calc ‖dRot‖ * (0.03901 / (LC - 0.03901)) + 0.023
        ≤ 1.0001 * (0.03901 / (23.46 - 0.03901)) + 0.023 := by gcongr
      _ ≤ 0.0259 := by norm_num
  · calc ‖dRot‖ ^ 2 * (0.32 * 0.03901 + LC * 0.0000034) ^ 2 / (4 * 0.023) + ‖dRot‖ * 0.005668
        ≤ 1.0001 ^ 2 * (0.32 * 0.03901 + 23.47 * 0.0000034) ^ 2 / (4 * 0.023) + 1.0001 * 0.005668 := by
          gcongr
      _ ≤ 0.0074 := by norm_num

/-- **The per-t clause of `band` on the sector from the centre.** -/
theorem bandCoreS_op {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (A : StreamPencil VK.E₁) (B : VK.E₁ →L[ℂ] VK.E₁)
    (hs : centreSplit A B) (hc : centreCoreS (St := St) B) :
    ∀ t ∈ closedBall (0:ℂ) 1,
    (∃ (n : ℕ) (B : ↥(odd ℛ) →L[ℂ] ↥(odd ℛ)) (Λ : ↥(odd ℛ) →L[ℂ] EuclideanSpace ℂ (Fin n))
         (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : ↥(odd ℛ) →L[ℂ] St) (g m : ↥(odd ℛ) → ℝ) (d : ℂ),
      (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
      (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta 1 : ℂ) * Complex.I ∧
      (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
        ((5404319552844595/18014398509481984:ℝ)-rotGamma 1)*‖w‖^2 ≤
          (d * (inner ℂ w ((A.compress ℛh).op t w) + z)).re + ‖Λ w‖^2) ∧
      (∀ x y, ‖inner ℂ y (((A.compress ℛh).op t - B) x)‖ ≤
        0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
        (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
      (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
         (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → ↥(odd ℛ))
         (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
        (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
        (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
          ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
          ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
        (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) := by
  intro t ht
  obtain ⟨R₁, R₂, hA, h1, h2⟩ := hs t ht
  obtain ⟨n, Λ, f, P, hP, hlow, hfac⟩ := hc
  obtain ⟨hlg, hlm⟩ := reserves_k1_cut
  have hA' : (A.compress ℛh).op t = compressL ℛh B + compressL ℛh R₁ + compressL ℛh R₂ := by
    rw [op_compress, hA, map_add, map_add]
  have h1' : ∀ v w : ↥(odd ℛ), ‖inner ℂ w (compressL ℛh R₁ v)‖ ≤ LC * 92 * 0.00000048 * ‖v‖ * ‖w‖ :=
    fun v w => by rw [inner_compressL]; exact h1 v w
  have h1'' : ∀ v w : ↥(odd ℛ), ‖inner ℂ w (compressL ℛh R₁ v)‖ ≤ LC * 0.00000048 * 92 * ‖v‖ * ‖w‖ := by
    have hDc : LC * 0.00000048 * 92 = LC * 92 * 0.00000048 := by ring
    rw [hDc]; exact h1'
  have h2' : ∀ v w : ↥(odd ℛ), ‖inner ℂ w (compressL ℛh R₂ v)‖ ≤
      0.03901 / (LC - 0.03901) * gSemi (v : VK.E₁) * gSemi (w : VK.E₁) +
      (0.32 * 0.03901 + LC * 0.0000034) * mSemi (v : VK.E₁) * gSemi (w : VK.E₁) +
      0.005668 * mSemi (v : VK.E₁) * mSemi (w : VK.E₁) :=
    fun v w => by rw [inner_compressL]; exact h2 v w
  refine ⟨n, compressL ℛh B, Λ, f, P, fun v => gSemi (v : VK.E₁), fun v => mSemi (v : VK.E₁), dRot, hP,
    fun v => VK.norm_γ_le (rotKappa 1) (v : VK.E₁), fun v => mSemi_le (v : VK.E₁),
    fun v => norm_nonneg _, fun v => norm_nonneg _, rfl, ?_, ?_, hfac⟩
  · exact Centre.lower_of_centre (compressL ℛh B) ((A.compress ℛh).op t) _ _ hA' Λ
      (fun v => gSemi (v : VK.E₁)) (fun v => mSemi (v : VK.E₁)) (fun v => norm_nonneg _)
      (fun v => norm_nonneg _) dRot (θ := 0.023) (by norm_num)
      (Centre.diag_of_bilin _ h1'') h2' hlg hlm hlow
  · exact Centre.compare_of_split (compressL ℛh B) ((A.compress ℛh).op t) _ _ hA'
      (fun v => gSemi (v : VK.E₁)) (fun v => mSemi (v : VK.E₁)) h1' h2'

/-- `band` of `cylinder_wake_sector`'s `bandData`, for `R := ℛ`, `V := trialV TA`, `em := VK.em (rotKappa 1)`,
`rT := Stress.rT TA`, `Mass := VK.Mass`, `Stress := St`. -/
def bandS (TA : TrialData.TrialArchive) {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (A : StreamPencil ↥(odd ℛ)) (s : ℂ) (d₀ e₀ f₀ : ℝ) : Prop :=
  (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
  (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC s t j • colS ℛh (trialV TA) 0 j) ∧
  (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star s) t j • colS ℛh (trialV TA) 1 j) ∧
  (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
  ∃ ι : ↥(odd ℛ) →ₗ[ℂ] VK.Mass, (∀ x, ‖ι x‖ ≤ ‖x‖ / massScale) ∧
  (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ)*inner ℂ (ι y) (ι x)) ∧
  ‖ι (A.U 0)‖ ≤ chainWeightU ∧ ‖ι (A.Z 0)‖ ≤ chainWeightZ ∧
  ∀ t ∈ closedBall (0:ℂ) 1,
    (∃ (n : ℕ) (B : ↥(odd ℛ) →L[ℂ] ↥(odd ℛ)) (Λ : ↥(odd ℛ) →L[ℂ] EuclideanSpace ℂ (Fin n))
         (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : ↥(odd ℛ) →L[ℂ] St) (g m : ↥(odd ℛ) → ℝ) (d : ℂ),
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
         (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → ↥(odd ℛ))
         (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
        (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
        (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
          ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
          ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
        (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
    ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (emS (VK.em (rotKappa 1))) (_root_.Karman.Wake.Stress.rT TA) 0 i‖ ≤ d₀ ∧
    ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
      ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (emS (VK.em (rotKappa 1))) (_root_.Karman.Wake.Stress.rT TA) 1 i‖ ≤ e₀ ∧
    ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
      ∑ i ∈ Finset.range 13, monoC s t i • stressRep (emS (VK.em (rotKappa 1))) (_root_.Karman.Wake.Stress.rT TA) 0 i)‖ ≤ f₀)

/-- **`band` of the compressed pencil from E₁ facts.** -/
theorem bandS_of_E1 (TA : TrialData.TrialArchive) {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (A : StreamPencil VK.E₁) (s : ℂ) (d₀ e₀ f₀ : ℝ)
    (hU : ∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC s t j • trialV TA 0 j)
    (hZ : ∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star s) t j • trialV TA 1 j)
    (hu : ‖A.u‖ = 1) (hz : ‖A.z‖ = 1) (hu' : ℛ A.u = -A.u) (hz' : ℛ A.z = -A.z)
    (hrq : ∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z)
    (hM : A.M = (T0 : ℂ) • VK.massOp (rotKappa 1))
    (hwU : ‖VK.ι (rotKappa 1) (A.U 0)‖ ≤ chainWeightU) (hwZ : ‖VK.ι (rotKappa 1) (A.Z 0)‖ ≤ chainWeightZ)
    (hsplit : centreSplit A centreB) (hC : centreCoreS (St := St) centreB)
    (hst : ∀ t ∈ closedBall (0:ℂ) 1,
      ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i •
          stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i‖ ≤ d₀ ∧
      ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
          ∑ i ∈ Finset.range 13, monoC (star s) (star t) i •
            stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 1 i‖ ≤ e₀ ∧
      ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i •
          stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i)‖ ≤ f₀) :
    bandS TA (St := St) (A.compress ℛh) s d₀ e₀ f₀ := by
  have oddU : ∀ t, ℛ (A.U t) = -A.U t := fun t => by
    rw [hU t]; exact SectorFacts.reflV_trialU (trialV TA) (SectorFacts.reflV_trialV TA) s t
  have oddZ : ∀ t, ℛ (A.Z t) = -A.Z t := fun t => by
    rw [hZ t]; exact SectorFacts.reflV_trialZ (trialV TA) (SectorFacts.reflV_trialV TA) s t
  have eU : ∀ t, (((A.compress ℛh).U t : ↥(odd ℛ)) : VK.E₁) = A.U t := fun t => coe_proj_of_odd ℛh (oddU t)
  have eZ : ∀ t, (((A.compress ℛh).Z t : ↥(odd ℛ)) : VK.E₁) = A.Z t := fun t => coe_proj_of_odd ℛh (oddZ t)
  obtain ⟨r, q, hr, hq⟩ := hrq
  refine ⟨?_, ?_, fun t => ?_, fun t => ?_, ⟨r, q, ?_, ?_⟩,
    (VK.ι (rotKappa 1)).toLinearMap ∘ₗ (odd ℛ).subtype, fun x => VK.mass_clause.1 (x : VK.E₁),
    fun x y => ?_, ?_, ?_, fun t ht => ?_⟩
  · show ‖proj ℛh A.u‖ = 1
    rw [norm_coe_proj_of_odd ℛh hu']; exact hu
  · show ‖proj ℛh A.z‖ = 1
    rw [norm_coe_proj_of_odd ℛh hz']; exact hz
  · show proj ℛh (A.U t) = _
    rw [hU t, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  · show proj ℛh (A.Z t) = _
    rw [hZ t, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  · show proj ℛh (A.U 0) = r • proj ℛh A.u
    rw [hr, map_smul]
  · show proj ℛh (A.Z 0) = q • proj ℛh A.z
    rw [hq, map_smul]
  · show inner ℂ y (compressL ℛh A.M x) = _
    rw [inner_compressL, hM]
    exact VK.mass_clause.2 (x : VK.E₁) (y : VK.E₁)
  · show ‖VK.ι (rotKappa 1) (((A.compress ℛh).U 0 : ↥(odd ℛ)) : VK.E₁)‖ ≤ chainWeightU
    rw [eU 0]; exact hwU
  · show ‖VK.ι (rotKappa 1) (((A.compress ℛh).Z 0 : ↥(odd ℛ)) : VK.E₁)‖ ≤ chainWeightZ
    rw [eZ 0]; exact hwZ
  · obtain ⟨s1, s2, s3⟩ := hst t ht
    have key : (A.compress ℛh).op t ((A.compress ℛh).U t) - ∑ i ∈ Finset.range 13, monoC s t i •
        stressRep (emS (VK.em (rotKappa 1))) (_root_.Karman.Wake.Stress.rT TA) 0 i =
        proj ℛh (A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i •
          stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 0 i) := by
      rw [op_compress, compress_U, compressL_proj ℛh _ (oddU t)]
      simp only [map_sub, map_sum, map_smul, stressRep_emS ℛh]
    have keyZ : ContinuousLinearMap.adjoint ((A.compress ℛh).op t) ((A.compress ℛh).Z (star t)) -
        ∑ i ∈ Finset.range 13, monoC (star s) (star t) i •
          stressRep (emS (VK.em (rotKappa 1))) (_root_.Karman.Wake.Stress.rT TA) 1 i =
        proj ℛh (ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
          ∑ i ∈ Finset.range 13, monoC (star s) (star t) i •
            stressRep (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA) 1 i) := by
      rw [op_compress, adjoint_compressL, compress_Z, compressL_proj ℛh _ (oddZ _)]
      simp only [map_sub, map_sum, map_smul, stressRep_emS ℛh]
    refine ⟨bandCoreS_op A centreB hsplit hC t ht, ?_, ?_, ?_⟩
    · rw [key]; exact (norm_proj_le ℛh _).trans s1
    · rw [keyZ]; exact (norm_proj_le ℛh _).trans s2
    · rw [key, inner_proj, eZ]; exact s3

/-- **The binder `bandData` of `cylinder_wake_sector` from the sector centre statement.** -/
theorem bandDataS_of_centre {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (TA : TrialData.TrialArchive) (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l)
    (hWf' : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z)
    (hF : SteadyField o F raw outside) (hP : BaseChangeCertified)
    (hTrial : (∀ l ∈ J, ∀ᶠ x in 𝓝 l, trialCl (trialPencil TA W x)) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014), trialCl (trialFrozen TA Wf l z)))
    (hC : centreCoreS (St := St) centreB)
    (hJet : JetCertified (trialV TA) (VK.em (rotKappa 1)) (_root_.Karman.Wake.Stress.rT TA))
    (hChain : JetChainCertified) (hR : RemOpen TA Wf) :
    let band := fun (A : StreamPencil ↥(odd ℛ)) (s : ℂ) (d₀ e₀ f₀ : ℝ) =>
      (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
      (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC s t j • colS ℛh (trialV TA) 0 j) ∧
      (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star s) t j • colS ℛh (trialV TA) 1 j) ∧
      (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
      ∃ ι : ↥(odd ℛ) →ₗ[ℂ] VK.Mass, (∀ x, ‖ι x‖ ≤ ‖x‖ / massScale) ∧
      (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ)*inner ℂ (ι y) (ι x)) ∧
      ‖ι (A.U 0)‖ ≤ chainWeightU ∧ ‖ι (A.Z 0)‖ ≤ chainWeightZ ∧
      ∀ t ∈ closedBall (0:ℂ) 1,
        (∃ (n : ℕ) (B : ↥(odd ℛ) →L[ℂ] ↥(odd ℛ)) (Λ : ↥(odd ℛ) →L[ℂ] EuclideanSpace ℂ (Fin n))
             (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : ↥(odd ℛ) →L[ℂ] St) (g m : ↥(odd ℛ) → ℝ) (d : ℂ),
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
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → ↥(odd ℛ))
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((rotUpper 1 true-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
        ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • stressRep (emS (VK.em (rotKappa 1))) (_root_.Karman.Wake.Stress.rT TA) 0 i‖ ≤ d₀ ∧
        ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
          ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • stressRep (emS (VK.em (rotKappa 1))) (_root_.Karman.Wake.Stress.rT TA) 1 i‖ ≤ e₀ ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
          ∑ i ∈ Finset.range 13, monoC s t i • stressRep (emS (VK.em (rotKappa 1))) (_root_.Karman.Wake.Stress.rT TA) 0 i)‖ ≤ f₀)
    (∀ l ∈ J, ∀ᶠ x in 𝓝 l, band (realS ℛh (trialPencil TA W) x) (scaled x) chainDReal chainEReal chainFReal) ∧
    (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014),
      band (frozenS ℛh (trialFrozen TA Wf) l z) ((z - (LC:ℂ)) / (H0:ℂ)) chainDFrozen chainEFrozen chainFFrozen) := by
  intro band
  have hWf : ∀ l : ℝ, Wf l l = W l := by
    intro l; rw [hW, hWf']; exact frozenWae_centre _ l
  constructor
  · intro l hl
    have hO : Ioo (23.4607 : ℝ) 23.4672 ∈ 𝓝 l := Ioo_mem_nhds (J_sub_steady hl).1 (J_sub_steady hl).2
    filter_upwards [hTrial.1 l hl, hO] with x hx hxs
    obtain ⟨φ, hs⟩ := steadyCmp_of_field hF hxs
    have hsplit : centreSplit (trialPencil TA W x) centreB :=
      centreSplit_real TA W ((abs_sub_LC_of hxs).trans (by norm_num)) (by rw [hW]) hs hP
    obtain ⟨hU, hZ, hwU, hwZ⟩ := hx
    obtain ⟨s1, s2, s3, s4, s5⟩ := VK.pencilAt_band_shape (trialV TA) (x : ℂ) (W x)
    have hPeq : trialPencil TA W x = trialFrozen TA Wf x (x:ℂ) := by
      show VK.realPencil (trialV TA) W x = VK.frozenPencil (trialV TA) Wf x (x:ℂ)
      unfold VK.realPencil VK.frozenPencil
      rw [hWf]
    have hsc : ((scaled x : ℝ) : ℂ) = ((x:ℂ) - (LC:ℂ)) / (H0:ℂ) := by
      simp only [scaled]; push_cast; ring
    have hz : (x:ℂ) ∈ ball (x:ℂ) 0.0141 := mem_ball_self (by norm_num)
    exact bandS_of_E1 TA (trialPencil TA W x) ((scaled x : ℝ) : ℂ) chainDReal chainEReal chainFReal
      (fun t => by rw [hsc]; exact s1 t) (fun t => by rw [hsc]; exact s2 t) (s4 hU) (s5 hZ)
      (SectorFacts.reflV_unitOf (SectorFacts.reflV_trialU _ (SectorFacts.reflV_trialV TA) _ 0))
      (SectorFacts.reflV_unitOf (SectorFacts.reflV_trialZ _ (SectorFacts.reflV_trialV TA) _ 0))
      s3 rfl hwU hwZ hsplit hC (fun t ht => by
        rw [hPeq, hsc]
        exact stress_of_rem TA Wf hJet hChain hR x x hxs hz 0.000010 0.11 (real_scale hxs) (by norm_num)
          nonlinear_real tail_real t ht)
  · intro l hl
    have hl' : l ∈ Ioo (23.4607 : ℝ) 23.4672 := J_sub_steady hl
    have hB : ball (l:ℂ) 0.0141 ∈ 𝓝ˢ (closedBall (l:ℂ) 0.014) :=
      isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (by norm_num))
    filter_upwards [hTrial.2 l hl, hB] with z hz hzb
    obtain ⟨φ, hs⟩ := steadyCmp_of_field hF hl'
    have hzl : ‖z - l‖ ≤ 0.0141 := by rw [← dist_eq_norm]; exact (mem_ball.1 hzb).le
    have hsplit : centreSplit (trialFrozen TA Wf l z) centreB :=
      centreSplit_frozen TA Wf (abs_sub_LC_of hl') hzl (by rw [hWf']) hs hP
    obtain ⟨hU, hZ, hwU, hwZ⟩ := hz
    obtain ⟨s1, s2, s3, s4, s5⟩ := VK.pencilAt_band_shape (trialV TA) z (Wf l z)
    exact bandS_of_E1 TA (trialFrozen TA Wf l z) ((z - (LC:ℂ)) / (H0:ℂ)) chainDFrozen chainEFrozen
      chainFFrozen s1 s2 (s4 hU) (s5 hZ)
      (SectorFacts.reflV_unitOf (SectorFacts.reflV_trialU _ (SectorFacts.reflV_trialV TA) _ 0))
      (SectorFacts.reflV_unitOf (SectorFacts.reflV_trialZ _ (SectorFacts.reflV_trialV TA) _ 0))
      s3 rfl hwU hwZ hsplit hC (fun t ht =>
        stress_of_rem TA Wf hJet hChain hR l z hl' hzb 0.000025 0.46 (frozen_scale hl hzb) (by norm_num)
          nonlinear_frozen tail_frozen t ht)

end BandSector

#print axioms BandSector.reserves_k1_cut
#print axioms BandSector.bandCoreS_op
#print axioms BandSector.bandS_of_E1
#print axioms BandSector.bandDataS_of_centre

end Karman.Wake
