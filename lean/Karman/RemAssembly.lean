import Karman.RemAB
import Karman.BandRem
import Karman.StressRepConv
import Karman.ConvRep
import Karman.BaseVariation
import Karman.WakeFlow

/-!
# `RemOpen` from the convection representers, the slots, the steady correction and the base remainder

`RemOpen TA Wf` (`BandRem.lean`) is assembled here from four inputs:
* `ConvRep TA (baseTransport LC) convT₁` (the convection representers; with `HQOrth` and `baseLocOpen`, both proved,
  it gives the stress identity `pencil_sub_stress_direct_conv` / `_adjoint_conv`);
* `MoveWeightsCertified TA` (the (b) premise of the slot weights; `rem_ab`);
* `SteadyField`: at each λ ∈ (23.4607, 23.4672), the steady correction g has a bounded Lipschitz representative on Ω,
  zero on r = 1, with ∫_{1<r<1600} |∇g|² ≤ G² (G = 1.437e-8, and tightG on the tight interval) and |g| ≤ 2e-6 for
  r ≥ 1600 (PROVED §8 item 1: inner gradient error < 1.437e-8, outer sup error ≤ 3.045e-7);
* `BaseRem`: the base flow's change beyond affine, `C = 𝒯(e₁ + C(λ)) + 𝒯_ℂ(C(z) − C(λ)) − T₀ − s T₁`, on the trial
  polynomials: four bounds with `nonlinear S` and the weights w₄, w₃. It involves only the base flow (pinned
  data) and the trials: no steady-branch object.

The identity: the residual is `Σ monoC • (rK z 𝒦 V + λ_c (W − T₀ − s T₁) V)` with `W = Wf λ z = 𝒯(e₁ + C(λ)) + 𝒯(g)
+ 𝒯_ℂ(C(z) − C(λ))`, so `a = λ_c 𝒯(1_D g)U`, `b = λ_c 𝒯(1_{Dᶜ} g)U`, `c = λ_c C U`, and the reciprocal remainder
`rK z = λ_c/(λ_c + h) − (1 − h/λ_c + (h/λ_c)²)` multiplies `𝒦 U` with ‖𝒦‖ ≤ 1.
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology InnerProduct ComplexConjugate
open JetData

/-- `rK z` is the exact reciprocal remainder of `remainders`. -/
theorem rK_rem (z : ℂ) :
    Stress.rK z = (LC : ℂ) / ((LC : ℂ) + (z - LC)) - (1 - (z - LC) / LC + ((z - LC) / LC) ^ 2) := by
  have hL : (LC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num [LC])
  have hH : (H0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num [H0])
  have h1 : Stress.eta * ((z - LC) / H0) = -((z - LC) / LC) := by
    unfold Stress.eta
    field_simp <;> ring
  have h2 : Stress.eta ^ 2 * ((z - LC) / H0) ^ 2 = ((z - LC) / LC) ^ 2 := by
    rw [← mul_pow, h1, neg_sq]
  rw [Stress.rK, h1, h2, show (LC : ℂ) + (z - LC) = z by ring]
  ring

/-- ‖𝒦 x‖ ≤ ‖x‖ (𝒦 = γ*γ, ‖γ‖ ≤ 1). -/
theorem norm_gradOp_le (x : VK.E₁) : ‖VK.gradOp (rotKappa 1) x‖ ≤ ‖x‖ := by
  unfold VK.gradOp
  rw [ContinuousLinearMap.comp_apply]
  have h1 : ‖VK.γ (rotKappa 1)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [one_mul]; exact VK.norm_γ_le _ y
  calc ‖ContinuousLinearMap.adjoint (VK.γ (rotKappa 1)) (VK.γ (rotKappa 1) x)‖
      ≤ ‖ContinuousLinearMap.adjoint (VK.γ (rotKappa 1))‖ * ‖VK.γ (rotKappa 1) x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖VK.γ (rotKappa 1)‖ * ‖VK.γ (rotKappa 1) x‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * ‖x‖ := mul_le_mul h1 (VK.norm_γ_le _ x) (norm_nonneg _) zero_le_one
    _ = ‖x‖ := one_mul _

/-- Collecting the trial sum of the stress identity. -/
theorem sum_split {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (c : ℕ → ℂ) (V : ℕ → E)
    (r : ℂ) (K X : E →L[ℂ] E) :
    ∑ n : Fin 6, c n • (r • K (V n) + (LC : ℂ) • X (V n)) =
      r • K (∑ j ∈ Finset.range 6, c j • V j) + (LC : ℂ) • X (∑ j ∈ Finset.range 6, c j • V j) := by
  rw [Fin.sum_univ_eq_sum_range (fun n => c n • (r • K (V n) + (LC : ℂ) • X (V n))) 6]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- The steady correction's field statements used by `RemOpen` (steady-group outputs). -/
def SteadyField {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow) : Prop :=
  ∀ l ∈ Ioo (23.4607 : ℝ) 23.4672,
    let g := correction l (wakeFlow o F raw outside l).vel
    Measurable g ∧ (∃ B : ℝ, ∀ x k, |g x k| ≤ B) ∧
    ∃ φ : Point → Idx → ℝ, Measurable φ ∧ (∃ B : ℝ, ∀ x k, |φ x k| ≤ B) ∧
      (∃ K : NNReal, LipschitzWith K φ) ∧ (∀ x, radius x = 1 → φ x = 0) ∧ φ =ᵐ[dx] g ∧
      ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ 0.00000001437 ^ 2 ∧
      (l ∈ Icc 23.463916 23.464021 → ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ tightG ^ 2) ∧
      (∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ 0.000002 ^ 2)

/-- The base flow's change beyond affine on the trial polynomials (only base-flow and trial objects). -/
def BaseRem (TA : TrialData.TrialArchive) : Prop :=
  ∀ l ∈ Ioo (23.4607 : ℝ) 23.4672, ∀ z ∈ ball (l:ℂ) 0.0141, ∀ S : ℝ,
    ‖(z - (LC:ℂ)) / (H0:ℂ)‖ ≤ S → S ≤ 0.6251 → ∀ t : ℂ, ‖t‖ ≤ 1 →
    let s := (z - (LC:ℂ)) / (H0:ℂ)
    let C := baseTransport l + transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k) -
      baseTransport LC - s • Stress.convT₁
    let U := VK.trialU (trialV TA) s t
    let Z := VK.trialZ (trialV TA) s (star t)
    ‖(LC:ℂ) • C U‖ ≤ nonlinear S * weight 4 ∧ ‖inner ℂ Z ((LC:ℂ) • C U)‖ ≤ nonlinear S * weight 3 ∧
    ‖(LC:ℂ) • ContinuousLinearMap.adjoint C Z‖ ≤ nonlinear S * ‖Z‖ / 0.186 ∧
    ‖inner ℂ U ((LC:ℂ) • ContinuousLinearMap.adjoint C Z)‖ ≤ nonlinear S * weight 3

/-- **`RemOpen` from `ConvRep`, `MoveWeightsCertified`, `SteadyField` and `BaseRem`.** -/
theorem remOpen_of (TA : TrialData.TrialArchive) {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    (hWf' : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z)
    (hConv : Stress.ConvRep TA (baseTransport LC) Stress.convT₁) (hMove : MoveW.MoveWeightsCertified TA)
    (hSteady : SteadyField o F raw outside) (hBase : BaseRem TA) : RemOpen TA Wf := by
  intro l hl z hz
  dsimp only
  intro S G hs hS hG D hD t ht
  obtain ⟨hgm, ⟨Bg, hgB⟩, φ, hφm, ⟨B, hφB⟩, ⟨K, hφK⟩, hφ1, hφg, hE, hEt, hout⟩ := hSteady l hl
  have ht1 : ‖t‖ ≤ 1 := ht.trans hD
  have hs1 : ‖(z - (LC:ℂ)) / (H0:ℂ)‖ ≤ 1 := hs.trans (hS.trans (by norm_num))
  have haU : ∀ j : Fin 6, ‖monoC ((z - (LC:ℂ)) / (H0:ℂ)) t j‖ ≤ 1 :=
    fun j => norm_monoC_le_one hs1 ht1 j
  have haZ : ∀ j : Fin 6, ‖monoC (star ((z - (LC:ℂ)) / (H0:ℂ))) (star t) j‖ ≤ 1 :=
    fun j => norm_monoC_le_one (by rwa [norm_star]) (by rwa [norm_star]) j
  have hGE : 0 ≤ G ∧ ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ G ^ 2 := by
    rcases hG with rfl | ⟨hl', rfl⟩
    · exact ⟨by norm_num, hE⟩
    · exact ⟨by norm_num [tightG], hEt hl'⟩
  obtain ⟨ra, rb, rza, rzb, raa, rab, rua, rub⟩ :=
    MoveW.rem_ab TA hMove _ t haU haZ φ hφK hφ1 hφm hφB hGE.1 hGE.2 hout
  obtain ⟨c1, c2, c3, c4⟩ := hBase l hl z hz S hs hS t ht1
  -- the transport block
  set T₁ := transOpOf (innerSet.indicator φ)
  set T₂ := transOpOf (innerSetᶜ.indicator φ)
  set C := baseTransport l + transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k) -
      baseTransport LC - ((z - (LC:ℂ)) / (H0:ℂ)) • Stress.convT₁ with hCdef
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hφB (0, 0) 0)
  have hS' := measurableSet_innerSet
  have ind_le : ∀ (S : Set Point) x k, |S.indicator φ x k| ≤ B := fun S x k => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hφB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  have hgφ : transOpOf (correction l (wakeFlow o F raw outside l).vel) = T₁ + T₂ := by
    have e1 : transOpOf (correction l (wakeFlow o F raw outside l).vel) = transOpOf φ := by
      rw [transOpOf_eq hgm hgB, transOpOf_eq hφm hφB]
      exact VK.transOp_congr_ae _ _ _ _ _ hφg.symm
    rw [e1]
    conv_lhs => rw [← Set.indicator_self_add_compl innerSet φ]
    exact transOpOf_add (hφm.indicator hS') (hφm.indicator hS'.compl) (ind_le innerSet) (ind_le innerSetᶜ)
  have hX : Wf l z - baseTransport LC - ((z - (LC:ℂ)) / (H0:ℂ)) • Stress.convT₁ = T₁ + T₂ + C := by
    simp only [hWf', frozenWae, realW]
    rw [hCdef, ← hgφ]
    abel
  have hXa : ContinuousLinearMap.adjoint (Wf l z) - ContinuousLinearMap.adjoint (baseTransport LC) -
      star ((z - (LC:ℂ)) / (H0:ℂ)) • ContinuousLinearMap.adjoint Stress.convT₁ =
      ContinuousLinearMap.adjoint T₁ + ContinuousLinearMap.adjoint T₂ + ContinuousLinearMap.adjoint C := by
    have hadd : ContinuousLinearMap.adjoint (T₁ + T₂ + C) =
        ContinuousLinearMap.adjoint T₁ + ContinuousLinearMap.adjoint T₂ + ContinuousLinearMap.adjoint C := by
      simp only [map_add]
    rw [← hadd, ← hX]
    simp only [map_sub, map_smulₛₗ, starRingEnd_apply]
  have hU : (trialFrozen TA Wf l z).U t = VK.trialU (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) t := rfl
  have hZ : (trialFrozen TA Wf l z).Z (star t) =
      VK.trialZ (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) (star t) := rfl
  have hdir := Stress.pencil_sub_stress_direct_conv TA hConv (Wf l z) z t
  have hadj := Stress.pencil_sub_stress_adjoint_conv TA hConv (Wf l z) z t
  rw [sum_split (monoC ((z - (LC:ℂ)) / (H0:ℂ)) t) (trialV TA 0) (Stress.rK z) (VK.gradOp (rotKappa 1))] at hdir
  rw [sum_split (monoC (star ((z - (LC:ℂ)) / (H0:ℂ))) (star t)) (trialV TA 1) (conj (Stress.rK z))
    (VK.gradOp (rotKappa 1))] at hadj
  have hUdef : ∑ j ∈ Finset.range 6, monoC ((z - (LC:ℂ)) / (H0:ℂ)) t j • trialV TA 0 j =
      VK.trialU (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) t := rfl
  have hZdef : ∑ j ∈ Finset.range 6, monoC (star ((z - (LC:ℂ)) / (H0:ℂ))) (star t) j • trialV TA 1 j =
      VK.trialZ (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) (star t) := rfl
  rw [hX, hUdef] at hdir
  rw [hXa, hZdef] at hadj
  have hcoef : conj (Stress.rK z) =
      (LC:ℂ) / ((LC:ℂ) + star (z - LC)) - (1 - star (z - LC) / (LC:ℂ) + (star (z - LC) / (LC:ℂ)) ^ 2) := by
    rw [rK_rem]
    simp only [Complex.star_def, map_sub, map_add, map_div₀, map_pow, map_one, Complex.conj_ofReal]
  rw [rK_rem] at hdir
  rw [hcoef] at hadj
  rw [hU, hZ]
  refine ⟨⟨VK.gradOp (rotKappa 1), (LC:ℂ) • T₁ (VK.trialU (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) t),
    (LC:ℂ) • T₂ (VK.trialU (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) t),
    (LC:ℂ) • C (VK.trialU (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) t), norm_gradOp_le, ?_,
    ra, rb, c1, rza, rzb, c2⟩,
    VK.gradOp (rotKappa 1),
    (LC:ℂ) • ContinuousLinearMap.adjoint T₁ (VK.trialZ (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) (star t)),
    (LC:ℂ) • ContinuousLinearMap.adjoint T₂ (VK.trialZ (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) (star t)),
    (LC:ℂ) • ContinuousLinearMap.adjoint C (VK.trialZ (trialV TA) ((z - (LC:ℂ)) / (H0:ℂ)) (star t)),
    norm_gradOp_le, ?_, raa, rab, c3, rua, rub, c4⟩
  · refine hdir.trans ?_
    simp only [ContinuousLinearMap.add_apply, smul_add]
    abel
  · refine hadj.trans ?_
    simp only [ContinuousLinearMap.add_apply, smul_add]
    abel

#print axioms rK_rem
#print axioms remOpen_of

end Karman.Wake
