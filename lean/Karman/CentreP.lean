import Karman.BandSector
import Karman.LowCoreP

/-! # The k = 1 centre statement on the program's frequency: `centreBP` through the split and the band chain

Brief: `../notes/lean/factorisation/centreP-brief.md`. The k = 1 separation record certifies the factorisation clause
for the operator assembled with ω_P = fl(8.5561) = `LowCells.omP 1`, not for `centreB` (decimal 8.5561). Here

1. `centreBP` = 𝒦 + ω_P i 𝒩 + λ_c 𝒯(e₁ + C(λ_c)) on E₁, and `centreKP_one : Freq.centreKP 1 = centreBP`;
2. the comparison split on `centreBP`: `coefN_leP` (the 𝒩 coefficient against ω_P is still ≤ .005668: |NU − ω_P i|
   ≤ .000381 holds exactly, and .000381 + .10341·.03901 + T0 = .0056650… < .005668), `centreSplit_coreP`,
   `centreSplit_realP`, `centreSplit_frozenP` (copies of `centreSplit_core`, `centreSplit_real`, `centreSplit_frozen`);
3. the band chain on `centreBP`: `BandSector.bandS_of_E1P`, `BandSector.bandDataS_of_centreP`, whose conclusions
   are literally those of `bandS_of_E1`, `bandDataS_of_centre` (`bandCoreS_op` is generic in B).
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Metric Filter

/-! ## 1. The operator -/

/-- **The k = 1 centre operator of the separation record**: 𝒦 + ω_P i 𝒩 + λ_c 𝒯(e₁ + C(λ_c)), ω_P = fl(8.5561). -/
def centreBP : VK.E₁ →L[ℂ] VK.E₁ :=
  VK.gradOp (rotKappa 1) + ((LowCells.omP 1 : ℂ) * Complex.I) • VK.massOp (rotKappa 1) +
    (LC : ℂ) • baseTransport LC

/-- **`Freq.centreKP 1 = centreBP`** (on `Freq.HSK 1 = VK.E₁`). -/
theorem centreKP_one : (Freq.centreKP 1 : VK.E₁ →L[ℂ] VK.E₁) = centreBP := by
  unfold Freq.centreKP centreBP
  rfl

/-! ## 2. The split on `centreBP` -/

/-- |NU − ω_P i| ≤ .000381 (exact: the square of the left side is below .000381² by about 1.2·10⁻¹⁰). -/
lemma norm_NU_sub_leP : ‖NU - ((LowCells.omP 1 : ℝ) : ℂ) * Complex.I‖ ≤ 0.000381 := by
  have h : Complex.normSq (NU - ((LowCells.omP 1 : ℝ) : ℂ) * Complex.I) ≤ 0.000381 ^ 2 := by
    simp [Complex.normSq_apply, NU, LowCells.omP, LowCells.freqP]
    norm_num
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ 0.000381 by norm_num), Complex.norm_def]
  exact Real.sqrt_le_sqrt h

/-- **The 𝒩 coefficient against ω_P**: ‖NU + SLOPE(z − λ_c) + t T0 − ω_P i‖ ≤ .005668. -/
lemma coefN_leP {z t : ℂ} (hz : ‖z - LC‖ ≤ 0.03901) (ht : ‖t‖ ≤ 1) :
    ‖NU + SLOPE * (z - LC) + t * (T0 : ℂ) - ((LowCells.omP 1 : ℝ) : ℂ) * Complex.I‖ ≤ 0.005668 := by
  have e : NU + SLOPE * (z - LC) + t * (T0 : ℂ) - ((LowCells.omP 1 : ℝ) : ℂ) * Complex.I =
      (NU - ((LowCells.omP 1 : ℝ) : ℂ) * Complex.I) + SLOPE * (z - LC) + t * (T0 : ℂ) := by ring
  rw [e]
  obtain ⟨hT0, hT1⟩ := T0_bounds
  have h1 := norm_NU_sub_leP
  have h2 : ‖SLOPE * (z - LC)‖ ≤ 0.10341 * 0.03901 := by
    rw [norm_mul]; exact mul_le_mul norm_SLOPE_le hz (norm_nonneg _) (by norm_num)
  have h3 : ‖t * (T0 : ℂ)‖ ≤ 1 * 0.0012501 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT0]
    exact mul_le_mul ht hT1 hT0 (by norm_num)
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (NU - ((LowCells.omP 1 : ℝ) : ℂ) * Complex.I) (SLOPE * (z - LC))
  linarith


/-- **The core split on `centreBP`** (`centreSplit_core` with ω_P). For a pencil `pencilAt V z W'` with W' = 𝒯(e₁ + C(λ_c)) + D + 𝒯(g), `D` bounded by
`Md·‖∇w‖‖v‖₂`, |z − λ_c| ≤ .03901 and λ_c(Md + 2e-6) ≤ .32·.03901 + λ_c·3.4e-6, `centreSplit` holds. -/
theorem centreSplit_coreP {g φ : Point → Idx → ℝ} (hs : SteadyCmp g φ) (V : ℕ → ℕ → VK.E₁) (z : ℂ)
    (hz : ‖z - LC‖ ≤ 0.03901) (W' D : VK.E₁ →L[ℂ] VK.E₁) (hW' : W' = baseTransport LC + D + transOpOf g)
    {Md : ℝ} (hD : ∀ v w, ‖inner ℂ w (D v)‖ ≤ Md * gSemi w * mSemi v)
    (hMd : LC * Md + LC * 0.000002 ≤ 0.32 * 0.03901 + LC * 0.0000034) :
    centreSplit (VK.pencilAt V z W') centreBP := by
  intro t ht
  rw [mem_closedBall, dist_zero_right] at ht
  obtain ⟨-, -, -, -, hsplit⟩ := steady_inner_outer hs
  set Ti := transOpOf (innerSet.indicator φ)
  set To := transOpOf (innerSetᶜ.indicator φ)
  set K := VK.gradOp (rotKappa 1)
  set N := VK.massOp (rotKappa 1)
  set c₁ : ℂ := (LC : ℂ) / z - 1
  set c₂ : ℂ := NU + SLOPE * (z - LC) + t * (T0 : ℂ) - ((LowCells.omP 1 : ℝ) : ℂ) * Complex.I
  refine ⟨(LC : ℂ) • Ti, c₁ • K + c₂ • N + (LC : ℂ) • D + (LC : ℂ) • To, ?_, R1_bound hs, ?_⟩
  · show VK.pencilL z W' + t • VK.pencilM = _
    rw [VK.pencilL, VK.pencilM, hW', hsplit, centreBP]
    simp only [c₁, c₂, K, N]
    module
  · intro v w
    have e : inner ℂ w ((c₁ • K + c₂ • N + (LC : ℂ) • D + (LC : ℂ) • To) v) =
        c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v) +
        c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v) +
        (LC : ℂ) * inner ℂ w (D v) + (LC : ℂ) * inner ℂ w (To v) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
        inner_smul_right, K, N, VK.inner_gradOp, VK.inner_massOp]
    rw [e]
    obtain ⟨hL1, -⟩ := LC_gt
    have hLn : ‖(LC : ℂ)‖ = LC := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hgw := norm_nonneg (VK.γ (rotKappa 1) w)
    have hgv := norm_nonneg (VK.γ (rotKappa 1) v)
    have hmw := norm_nonneg (VK.ι (rotKappa 1) w)
    have hmv := norm_nonneg (VK.ι (rotKappa 1) v)
    have t1 : ‖c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v)‖ ≤
        0.03901 / (LC - 0.03901) * (gSemi w * gSemi v) := by
      rw [norm_mul]
      exact mul_le_mul (coefK_le hz) (norm_inner_le_norm _ _) (norm_nonneg _)
        (div_nonneg (by norm_num) (by linarith))
    have t2 : ‖c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v)‖ ≤
        0.005668 * (mSemi w * mSemi v) := by
      rw [norm_mul]
      exact mul_le_mul (coefN_leP hz ht) (norm_inner_le_norm _ _) (norm_nonneg _) (by norm_num)
    have t3 : ‖(LC : ℂ) * inner ℂ w (D v)‖ ≤ LC * (Md * gSemi w * mSemi v) := by
      rw [norm_mul, hLn]; exact mul_le_mul_of_nonneg_left (hD v w) (by linarith)
    have t4 : ‖(LC : ℂ) * inner ℂ w (To v)‖ ≤ LC * (0.000002 * gSemi w * mSemi v) := by
      rw [norm_mul, hLn]; exact mul_le_mul_of_nonneg_left (outer_bound hs v w) (by linarith)
    have t5 : (LC * Md + LC * 0.000002) * (gSemi w * mSemi v) ≤
        (0.32 * 0.03901 + LC * 0.0000034) * (gSemi w * mSemi v) :=
      mul_le_mul_of_nonneg_right hMd (mul_nonneg hgw hmv)
    have n1 := norm_add_le (c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v) +
        c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v) + (LC : ℂ) * inner ℂ w (D v))
      ((LC : ℂ) * inner ℂ w (To v))
    have n2 := norm_add_le (c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v) +
        c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v)) ((LC : ℂ) * inner ℂ w (D v))
    have n3 := norm_add_le (c₁ * inner ℂ (VK.γ (rotKappa 1) w) (VK.γ (rotKappa 1) v))
      (c₂ * inner ℂ (VK.ι (rotKappa 1) w) (VK.ι (rotKappa 1) v))
    have e5 : LC * (Md * gSemi w * mSemi v) + LC * (0.000002 * gSemi w * mSemi v) =
        (LC * Md + LC * 0.000002) * (gSemi w * mSemi v) := by ring
    nlinarith [t1, t2, t3, t4, t5, n1, n2, n3, e5]

/-- **`centreSplit` on `centreBP` for the real trial pencil.** -/
theorem centreSplit_realP (TA : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) {g φ : Point → Idx → ℝ}
    {x : ℝ} (hx : |x - LC| ≤ 0.03901) (hW : W x = realW g x) (hs : SteadyCmp g φ)
    (hP : BaseChangeCertified) : centreSplit (trialPencil TA W x) centreBP := by
  obtain ⟨hL1, hL2⟩ := LC_gt
  have hz : ‖(x : ℂ) - LC‖ ≤ 0.03901 := by rw [norm_ofReal_sub_LC]; exact hx
  refine centreSplit_coreP hs (trialV TA) (x : ℂ) hz (W x) (baseTransport x - baseTransport LC) ?_
    (baseChange_real hP (hx.trans (by norm_num))) ?_
  · rw [hW, realW]; abel
  · have e : LC * (0.304937 * |x - LC| / LC) = 0.304937 * |x - LC| := by
      field_simp
    rw [e]
    nlinarith [abs_nonneg (x - LC)]

/-- **`centreSplit` on `centreBP` for the frozen trial pencil.** -/
theorem centreSplit_frozenP (TA : TrialData.TrialArchive) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    {g φ : Point → Idx → ℝ} {l : ℝ} {z : ℂ} (hl : |l - LC| ≤ 0.005) (hzl : ‖z - l‖ ≤ 0.0141)
    (hWf : Wf l z = frozenWae g l z) (hs : SteadyCmp g φ) (hP : BaseChangeCertified) :
    centreSplit (trialFrozen TA Wf l z) centreBP := by
  obtain ⟨hL1, hL2⟩ := LC_gt
  have hz : ‖z - LC‖ ≤ 0.0191 := by
    have e : z - LC = (z - l) + ((l : ℂ) - LC) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_ofReal_sub_LC]; linarith
  refine centreSplit_coreP hs (trialV TA) z (hz.trans (by norm_num)) (Wf l z)
    (baseTransport l - baseTransport LC +
      transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k)) ?_
    (baseChange_frozen hP (hl.trans (by norm_num)) (hz.trans (by norm_num))) ?_
  · rw [hWf, frozenWae, realW]; abel
  · have e : LC * (2 * (0.304937 * ‖z - LC‖ / LC)) = 2 * 0.304937 * ‖z - LC‖ := by
      field_simp
    rw [e]
    nlinarith [norm_nonneg (z - LC)]


/-! ## 3. The band chain on `centreBP` -/

namespace BandSector
open Set Filter Metric
open scoped Topology InnerProduct
open JetData (monoC)
open Sector

/-- The shedding reflection on E₁. -/
local notation "ℛ" => VK.reflV (rotKappa 1)
/-- Its involution law. -/
local notation "ℛh" => VK.reflV_reflV (rotKappa 1)

/-- **`band` of the compressed pencil from E₁ facts, centre `centreBP`** (`bandS_of_E1` with the split and the centre statement on the program's operator). -/
theorem bandS_of_E1P (TA : TrialData.TrialArchive) {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (A : StreamPencil VK.E₁) (s : ℂ) (d₀ e₀ f₀ : ℝ)
    (hU : ∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC s t j • trialV TA 0 j)
    (hZ : ∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star s) t j • trialV TA 1 j)
    (hu : ‖A.u‖ = 1) (hz : ‖A.z‖ = 1) (hu' : ℛ A.u = -A.u) (hz' : ℛ A.z = -A.z)
    (hrq : ∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z)
    (hM : A.M = (T0 : ℂ) • VK.massOp (rotKappa 1))
    (hwU : ‖VK.ι (rotKappa 1) (A.U 0)‖ ≤ chainWeightU) (hwZ : ‖VK.ι (rotKappa 1) (A.Z 0)‖ ≤ chainWeightZ)
    (hsplit : centreSplit A centreBP) (hC : centreCoreS (St := St) centreBP)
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
    refine ⟨bandCoreS_op A centreBP hsplit hC t ht, ?_, ?_, ?_⟩
    · rw [key]; exact (norm_proj_le ℛh _).trans s1
    · rw [keyZ]; exact (norm_proj_le ℛh _).trans s2
    · rw [key, inner_proj, eZ]; exact s3

/-- **The binder `bandData` of `cylinder_wake_sector` from the sector centre statement on `centreBP`**: the conclusion of `bandDataS_of_centre` verbatim, the arguments in the same order. -/
theorem bandDataS_of_centreP {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (TA : TrialData.TrialArchive) (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l)
    (hWf' : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z)
    (hF : SteadyField o F raw outside) (hP : BaseChangeCertified)
    (hTrial : (∀ l ∈ J, ∀ᶠ x in 𝓝 l, trialCl (trialPencil TA W x)) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014), trialCl (trialFrozen TA Wf l z)))
    (hC : centreCoreS (St := St) centreBP)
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
    have hsplit : centreSplit (trialPencil TA W x) centreBP :=
      centreSplit_realP TA W ((abs_sub_LC_of hxs).trans (by norm_num)) (by rw [hW]) hs hP
    obtain ⟨hU, hZ, hwU, hwZ⟩ := hx
    obtain ⟨s1, s2, s3, s4, s5⟩ := VK.pencilAt_band_shape (trialV TA) (x : ℂ) (W x)
    have hPeq : trialPencil TA W x = trialFrozen TA Wf x (x:ℂ) := by
      show VK.realPencil (trialV TA) W x = VK.frozenPencil (trialV TA) Wf x (x:ℂ)
      unfold VK.realPencil VK.frozenPencil
      rw [hWf]
    have hsc : ((scaled x : ℝ) : ℂ) = ((x:ℂ) - (LC:ℂ)) / (H0:ℂ) := by
      simp only [scaled]; push_cast; ring
    have hz : (x:ℂ) ∈ ball (x:ℂ) 0.0141 := mem_ball_self (by norm_num)
    exact bandS_of_E1P TA (trialPencil TA W x) ((scaled x : ℝ) : ℂ) chainDReal chainEReal chainFReal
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
    have hsplit : centreSplit (trialFrozen TA Wf l z) centreBP :=
      centreSplit_frozenP TA Wf (abs_sub_LC_of hl') hzl (by rw [hWf']) hs hP
    obtain ⟨hU, hZ, hwU, hwZ⟩ := hz
    obtain ⟨s1, s2, s3, s4, s5⟩ := VK.pencilAt_band_shape (trialV TA) z (Wf l z)
    exact bandS_of_E1P TA (trialFrozen TA Wf l z) ((z - (LC:ℂ)) / (H0:ℂ)) chainDFrozen chainEFrozen
      chainFFrozen s1 s2 (s4 hU) (s5 hZ)
      (SectorFacts.reflV_unitOf (SectorFacts.reflV_trialU _ (SectorFacts.reflV_trialV TA) _ 0))
      (SectorFacts.reflV_unitOf (SectorFacts.reflV_trialZ _ (SectorFacts.reflV_trialV TA) _ 0))
      s3 rfl hwU hwZ hsplit hC (fun t ht =>
        stress_of_rem TA Wf hJet hChain hR l z hl' hzb 0.000025 0.46 (frozen_scale hl hzb) (by norm_num)
          nonlinear_frozen tail_frozen t ht)

end BandSector

end Karman.Wake

#print axioms Karman.Wake.centreKP_one
#print axioms Karman.Wake.coefN_leP
#print axioms Karman.Wake.centreSplit_coreP
#print axioms Karman.Wake.centreSplit_realP
#print axioms Karman.Wake.centreSplit_frozenP
#print axioms Karman.Wake.BandSector.bandS_of_E1P
#print axioms Karman.Wake.BandSector.bandDataS_of_centreP
