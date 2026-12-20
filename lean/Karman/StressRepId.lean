import Karman.StressL2
import Karman.StressRep
import Karman.ConcretePencil
import Karman.TrialFields

/-! # The representer identity for the stress columns

`notes/lean/stress-columns-spec.md`, item 4 with its 02:15 addendum. Each stress column `rT A k i`
(`StressColumns`) represents, through the feature isometry em = `VK.em (rotKappa 1)`, the coefficient of
monomial `i` of the Taylor-polynomial part of the pencil applied to the trial polynomial.

## Pieces of a stress term

`stressTerm A k n s` splits (pointwise, `termFlat_*`) into four flat triples:
* `curlP` = `(e^{−ξ} lap, 0, 0)`: em† of it is 𝒦 V (`emAdj_curlP`);
* `velP` = `(0, ψ_ξ, ψ_θ)`: em† of it is √κ 𝒩 V (`emAdj_velP`);
* `hqP` = `(e^{ξ} H, (H_ξ − Q_θ)/√κ, (H_θ + Q_ξ)/√κ)`: em† of it is 0 (BLOCKED, `HQOrth`);
* `convP` = the convection terms `convTerm adj o`: em† of it is λ_c 𝒯 V (direct) or λ_c 𝒯† V (adjoint),
  𝒯 = 𝒯(e₁ + C(λ_c)) at order 0 and its λ-derivative (times H0) at order 1 (BLOCKED, `ConvRep`).

with coefficients: order (0,0): `curlP + (ν/√κ) velP + hqP + convP 0`; order (1,0):
`η curlP + (H0 ν₁/√κ) velP + convP 1`; order (0,1): `(T0/√κ) velP`; order (2,0): `η² curlP`.

## Main results

* `emAdj_termT`: em†(stress term of trial n, shift s, side k) = `opTerm k T₀ T₁ s (V k n)`.
* `polySide_direct`, `polySide_adjoint`: the polynomial part `polySide A T₀ T₁ k s t` of the pencil on the
  trial polynomial equals `Σ_{i<13} monoC s t i • stressRep em (rT A) k i`, for all complex s, t.
* `pencil_sub_stress_direct`, `pencil_sub_stress_adjoint`: for every transport block `W` and complex `z, t`
  (s = (z − λ_c)/H0), the residual of the `bandData` clauses is exactly
  `Σ_{n<6} monoC s t n • (rK z • 𝒦 V₀ₙ + λ_c (W − T₀ − s T₁) V₀ₙ)` (direct) and its adjoint analogue,
  `rK z = λ_c/z − (1 + η s + η² s²)`.

Hypotheses: `BaseLocOpen` (being discharged elsewhere), and two BLOCKED ones: `HQOrth` (H/Q orthogonality)
and `ConvRep` (convection representers); `hqOrth_of_test`, `convRep_of_test` reduce both to test fields.
No coefficient of `stressTerm` disagrees with the pencil: the 𝒦, 𝒩 and `T0` coefficients are proved equal
here; the convection coefficients enter through `ConvRep` with the factor λ_c that `convTerm` carries
(`cc = λ_c/√κ` in the velocity slots, `λ_c` in the adjoint curl slot).
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter
open scoped ComplexConjugate Real

/-! ## 1. Linearity of `flatFeature` on square-integrable triples -/

/-- Both representatives of `flatFeature F` are in L²(Ω). -/
abbrev FL2 (F : Flat) : Prop := MemLp (curlFn F) 2 dx ∧ MemLp (velFn F) 2 dx

lemma flatFeature_of {F : Flat} (h : FL2 F) :
    flatFeature F = WithLp.toLp 2 (h.1.toLp _, h.2.toLp _) := by
  rw [flatFeature, dif_pos h]

lemma curlFn_add (F G : Flat) : curlFn (F + G) = curlFn F + curlFn G := by
  funext x; simp only [curlFn, atHalf, Pi.add_apply]; ring

lemma velFn_add (F G : Flat) : velFn (F + G) = velFn F + velFn G := by
  funext x; ext k; fin_cases k <;>
    simp only [velFn, atHalf, Pi.add_apply, PiLp.add_apply, PiLp.toLp_apply] <;> simp <;> ring

lemma curlFn_smul (c : ℂ) (F : Flat) : curlFn (c • F) = c • curlFn F := by
  funext x; simp only [curlFn, atHalf, Pi.smul_apply, smul_eq_mul]; ring

lemma velFn_smul (c : ℂ) (F : Flat) : velFn (c • F) = c • velFn F := by
  funext x; ext k; fin_cases k <;>
    simp only [velFn, atHalf, Pi.smul_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul] <;>
    simp <;> ring

lemma FL2.add {F G : Flat} (hF : FL2 F) (hG : FL2 G) : FL2 (F + G) := by
  refine ⟨?_, ?_⟩
  · rw [curlFn_add]; exact hF.1.add hG.1
  · rw [velFn_add]; exact hF.2.add hG.2

lemma FL2.smul (c : ℂ) {F : Flat} (hF : FL2 F) : FL2 (c • F) := by
  refine ⟨?_, ?_⟩
  · rw [curlFn_smul]; exact hF.1.const_smul c
  · rw [velFn_smul]; exact hF.2.const_smul c

lemma flatFeature_add {F G : Flat} (hF : FL2 F) (hG : FL2 G) :
    flatFeature (F + G) = flatFeature F + flatFeature G := by
  rw [flatFeature_of (hF.add hG), flatFeature_of hF, flatFeature_of hG, ← WithLp.toLp_add]
  congr 1
  refine Prod.ext ?_ ?_
  · show _ = hF.1.toLp _ + hG.1.toLp _
    rw [← MemLp.toLp_add hF.1 hG.1]
    exact MemLp.toLp_congr (hF.add hG).1 (hF.1.add hG.1) (ae_of_all _ fun x => by rw [curlFn_add])
  · show _ = hF.2.toLp _ + hG.2.toLp _
    rw [← MemLp.toLp_add hF.2 hG.2]
    exact MemLp.toLp_congr (hF.add hG).2 (hF.2.add hG.2) (ae_of_all _ fun x => by rw [velFn_add])

lemma flatFeature_smul (c : ℂ) {F : Flat} (hF : FL2 F) :
    flatFeature (c • F) = c • flatFeature F := by
  rw [flatFeature_of (hF.smul c), flatFeature_of hF, ← WithLp.toLp_smul]
  congr 1
  refine Prod.ext ?_ ?_
  · show _ = c • hF.1.toLp _
    rw [← MemLp.toLp_const_smul c hF.1]
    exact MemLp.toLp_congr (hF.smul c).1 (hF.1.const_smul c) (ae_of_all _ fun x => by rw [curlFn_smul])
  · show _ = c • hF.2.toLp _
    rw [← MemLp.toLp_const_smul c hF.2]
    exact MemLp.toLp_congr (hF.smul c).2 (hF.2.const_smul c) (ae_of_all _ fun x => by rw [velFn_smul])

/-- Every slot `Good` (`StressL2`). -/
def GoodF (F : Flat) : Prop := ∀ slot, Good (F slot)

lemma GoodF.fl2 {F : Flat} (h : GoodF F) : FL2 F :=
  ⟨memLp_curl F (h 0), memLp_vel F (h 1) (h 2)⟩

lemma GoodF.add {F G : Flat} (hF : GoodF F) (hG : GoodF G) : GoodF (F + G) :=
  fun slot => (hF slot).add (hG slot)

lemma GoodF.smul (c : ℂ) {F : Flat} (hF : GoodF F) : GoodF (c • F) :=
  fun slot => (hF slot).const_mul c

lemma flatFeature_sum {ι : Type*} (s : Finset ι) (F : ι → Flat) (h : ∀ i ∈ s, GoodF (F i)) :
    flatFeature (∑ i ∈ s, F i) = ∑ i ∈ s, flatFeature (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact flatFeature_zero
  | insert a s ha ih =>
    have hs : GoodF (∑ i ∈ s, F i) := by
      intro slot
      have e : (∑ i ∈ s, F i) slot = fun ξ θ => ∑ i ∈ s, F i slot ξ θ := by
        funext ξ θ; simp [Finset.sum_apply]
      rw [e]
      exact Good.sum s (fun i => F i slot) fun i hi => h i (Finset.mem_insert_of_mem hi) slot
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      flatFeature_add (h a (Finset.mem_insert_self a s)).fl2 hs.fl2,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-! ## 2. The curl and velocity halves of a feature -/

lemma velFn_curlHalf (a : ℝ → ℝ → ℂ) : velFn ![a, 0, 0] = 0 := by
  funext x; ext k; fin_cases k <;> simp [velFn, atHalf]

lemma curlFn_velHalf (b c : ℝ → ℝ → ℂ) : curlFn ![0, b, c] = 0 := by
  funext x; simp [curlFn, atHalf]

lemma curlFn_curlHalf (F : Flat) : curlFn ![F 0, 0, 0] = curlFn F := by
  funext x; simp [curlFn, atHalf]

lemma velFn_velHalf (F : Flat) : velFn ![0, F 1, F 2] = velFn F := by
  funext x; ext k; fin_cases k <;> simp [velFn, atHalf]

abbrev κ₁ : ℝ := rotKappa 1

/-- If `em v = flatFeature F` (both representatives L²), the curl half of `F` is `(curl v, 0)`. -/
lemma flatFeature_curlHalf {v : VK.E₁} {F : Flat} (hF : FL2 F) (hv : VK.em κ₁ v = flatFeature F) :
    flatFeature ![F 0, 0, 0] = WithLp.toLp 2 (VK.curlMap κ₁ v, (0 : VK.Mass)) := by
  have h1 : MemLp (curlFn ![F 0, 0, 0]) 2 dx := by rw [curlFn_curlHalf]; exact hF.1
  have h2 : MemLp (velFn ![F 0, 0, 0]) 2 dx := by rw [velFn_curlHalf]; exact MemLp.zero
  rw [flatFeature_of ⟨h1, h2⟩]
  rw [VK.em_apply, flatFeature_of hF] at hv
  have hc : VK.curlMap κ₁ v = hF.1.toLp _ := congrArg (fun p => (WithLp.ofLp p).1) hv
  congr 1
  refine Prod.ext ?_ ?_
  · show h1.toLp _ = VK.curlMap κ₁ v
    rw [hc]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by rw [curlFn_curlHalf])
  · show h2.toLp _ = 0
    exact Lp.ext ((MemLp.coeFn_toLp h2).trans
      (by rw [velFn_curlHalf]; exact (Lp.coeFn_zero _ _ _).symm))

/-- If `em v = flatFeature F`, the velocity half of `F` is `(0, √κ ι v)`. -/
lemma flatFeature_velHalf {v : VK.E₁} {F : Flat} (hF : FL2 F) (hv : VK.em κ₁ v = flatFeature F) :
    flatFeature ![0, F 1, F 2] =
      WithLp.toLp 2 ((0 : VK.CurlL2), ((Real.sqrt κ₁ : ℝ) : ℂ) • VK.ι κ₁ v) := by
  have h1 : MemLp (curlFn ![0, F 1, F 2]) 2 dx := by rw [curlFn_velHalf]; exact MemLp.zero
  have h2 : MemLp (velFn ![0, F 1, F 2]) 2 dx := by rw [velFn_velHalf]; exact hF.2
  rw [flatFeature_of ⟨h1, h2⟩]
  rw [VK.em_apply, flatFeature_of hF] at hv
  have hc : ((Real.sqrt κ₁ : ℝ) : ℂ) • VK.ι κ₁ v = hF.2.toLp _ :=
    congrArg (fun p => (WithLp.ofLp p).2) hv
  congr 1
  refine Prod.ext ?_ ?_
  · show h1.toLp _ = 0
    exact Lp.ext ((MemLp.coeFn_toLp h1).trans
      (by rw [curlFn_velHalf]; exact (Lp.coeFn_zero _ _ _).symm))
  · show h2.toLp _ = ((Real.sqrt κ₁ : ℝ) : ℂ) • VK.ι κ₁ v
    rw [hc]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by rw [velFn_velHalf])

/-- em† as a continuous linear map. -/
abbrev emAdj : VK.Feature →L[ℂ] VK.E₁ :=
  ContinuousLinearMap.adjoint (VK.em κ₁).toContinuousLinearMap

lemma inner_emAdj (u : VK.E₁) (X : VK.Feature) : inner ℂ u (emAdj X) = inner ℂ (VK.em κ₁ u) X :=
  ContinuousLinearMap.adjoint_inner_right _ u X

lemma sk_ne_zero : sk ≠ 0 := by
  have : 0 < Real.sqrt κ₁ := Real.sqrt_pos.2 (Fact.out : 0 < rotKappa 1)
  exact Complex.ofReal_ne_zero.2 this.ne'

lemma sk_mul_sk : sk * sk = (κ₁ : ℂ) := by
  rw [sk, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (Fact.out : 0 < rotKappa 1))]

lemma conj_sk : conj sk = sk := Complex.conj_ofReal _

/-- **The curl half represents 𝒦**: em†(curl v, 0) = 𝒦 v. -/
theorem emAdj_curlHalf {v : VK.E₁} {F : Flat} (hF : FL2 F) (hv : VK.em κ₁ v = flatFeature F) :
    emAdj (flatFeature ![F 0, 0, 0]) = VK.gradOp κ₁ v := by
  refine ext_inner_left ℂ fun u => ?_
  rw [inner_emAdj, flatFeature_curlHalf hF hv, VK.em_apply, VK.inner_gradOp,
    WithLp.prod_inner_apply]
  simp only [inner_zero_right, add_zero]
  exact VK.inner_curlMap κ₁ u v

/-- **The velocity half represents κ𝒩**: em†(0, √κ ι v) = κ 𝒩 v. -/
theorem emAdj_velHalf {v : VK.E₁} {F : Flat} (hF : FL2 F) (hv : VK.em κ₁ v = flatFeature F) :
    emAdj (flatFeature ![0, F 1, F 2]) = (κ₁ : ℂ) • VK.massOp κ₁ v := by
  refine ext_inner_left ℂ fun u => ?_
  rw [inner_emAdj, flatFeature_velHalf hF hv, VK.em_apply, inner_smul_right, VK.inner_massOp,
    WithLp.prod_inner_apply]
  simp only [inner_zero_right, zero_add, inner_smul_left, inner_smul_right]
  rw [show ((Real.sqrt κ₁ : ℝ) : ℂ) = sk from rfl, conj_sk, ← mul_assoc, sk_mul_sk]

/-! ## 3. The four pieces of a stress term (fields abstracted) -/

/-- `(f₀ lap, 0, 0)`. -/
def curlP (P : ℕ → ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℂ) : Flat := ![fun ξ θ => P 0 ξ θ * L ξ θ, 0, 0]

/-- `(0, ψ_ξ, ψ_θ)`. -/
def velP (Dx Dt : ℝ → ℝ → ℂ) : Flat := ![0, Dx, Dt]

/-- `(f₁ H, (H_ξ − Q_θ)/√κ, (H_θ + Q_ξ)/√κ)`. -/
def hqP (P : ℕ → ℝ → ℝ → ℂ) (H Q : ℂ → ℂ) : Flat :=
  ![fun ξ θ => P 1 ξ θ * H (pt ξ θ), fun ξ θ => sk⁻¹ * (auxDξ H ξ θ - auxDθ Q ξ θ),
    fun ξ θ => sk⁻¹ * (auxDθ H ξ θ + auxDξ Q ξ θ)]

/-- The convection triple `convOf P adj o` (`convTerm` with the fields abstracted). -/
def convP (P : ℕ → ℝ → ℝ → ℂ) (adj : Bool) (o : ℕ) (L Dx Dt : ℝ → ℝ → ℂ) : Flat :=
  fun slot ξ θ => convOf P adj o slot (L ξ θ) (Dx ξ θ) (Dt ξ θ) ξ θ

/-- `termOf` as a flat triple. -/
def termFlat (P : ℕ → ℝ → ℝ → ℂ) (adj : Bool) (L Dx Dt : ℝ → ℝ → ℂ) (H Q : ℂ → ℂ) (s : Fin 4) :
    Flat := fun slot ξ θ => termOf P adj L Dx Dt H Q s slot ξ θ

section Pieces
variable (P : ℕ → ℝ → ℝ → ℂ) (adj : Bool) (L Dx Dt : ℝ → ℝ → ℂ) (H Q : ℂ → ℂ)

lemma termFlat_0 : termFlat P adj L Dx Dt H Q 0 =
    curlP P L + (nuS adj / sk) • velP Dx Dt + hqP P H Q + convP P adj 0 L Dx Dt := by
  funext slot ξ θ
  fin_cases slot <;> simp [termFlat, termOf, curlP, velP, hqP, convP] <;> ring

lemma termFlat_1 : termFlat P adj L Dx Dt H Q 1 =
    eta • curlP P L + (H0 * slopeS adj / sk) • velP Dx Dt + convP P adj 1 L Dx Dt := by
  funext slot ξ θ
  fin_cases slot <;> simp [termFlat, termOf, curlP, velP, convP] <;> ring

lemma termFlat_2 : termFlat P adj L Dx Dt H Q 2 = ((T0 : ℂ) / sk) • velP Dx Dt := by
  funext slot ξ θ
  fin_cases slot <;> simp [termFlat, termOf, velP]

lemma termFlat_3 : termFlat P adj L Dx Dt H Q 3 = (eta ^ 2) • curlP P L := by
  funext slot ξ θ
  fin_cases slot <;> simp [termFlat, termOf, curlP] <;> ring

variable {P L Dx Dt H Q}

lemma goodF_curlP (h0 : Loc (P 0)) (hL : Good L) : GoodF (curlP P L) := by
  intro slot
  fin_cases slot
  · exact Good.mul h0 hL
  · exact Good.zero
  · exact Good.zero

lemma goodF_velP (hDx : Good Dx) (hDt : Good Dt) : GoodF (velP Dx Dt) := by
  intro slot
  fin_cases slot
  · exact Good.zero
  · exact hDx
  · exact hDt

lemma goodF_hqP (h1 : Loc (P 1)) (hH : Good (fun ξ θ => H (pt ξ θ))) (hHξ : Good (auxDξ H))
    (hHθ : Good (auxDθ H)) (hQξ : Good (auxDξ Q)) (hQθ : Good (auxDθ Q)) : GoodF (hqP P H Q) := by
  intro slot
  fin_cases slot
  · exact Good.mul h1 hH
  · exact Good.const_mul _ (hHξ.sub hQθ)
  · exact Good.const_mul _ (hHθ.add hQξ)

lemma goodF_convP (hP : ∀ m < 12, Loc (P m)) (o : ℕ) (ho : o < 2) (hL : Good L) (hDx : Good Dx)
    (hDt : Good Dt) : GoodF (convP P adj o L Dx Dt) := by
  have hP' : ∀ m, m < 7 → Loc (P (5 * o + m)) := fun m hm => hP _ (by omega)
  intro slot
  cases adj <;> fin_cases slot <;> simp only [convP, convOf] <;>
    simp <;>
    repeat' (first
      | exact Good.zero | exact hL | exact hDx | exact hDt
      | (apply hP') <;> norm_num
      | apply Loc.const_mul | apply Loc.neg
      | apply Good.add | apply Good.sub | apply Good.neg | apply Good.const_mul | apply Good.mul)

end Pieces

/-! ## 4. The pieces for the archive's trials -/

section Trial
variable (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6)

/-- The stream of trial `n` on side `k`. -/
abbrev psiT : ℂ → ℂ := trialPsi (A.coeff k n)

lemma curlP_trial : curlP progField (trialLap A k n) = ![streamFlat κ₁ (psiT A k n) 0, 0, 0] := by
  funext slot ξ θ
  fin_cases slot <;> simp [curlP, streamFlat, progField, trialLap, pt]

lemma velP_trial : velP (trialDx A k n) (trialDt A k n) =
    sk⁻¹ • ![0, streamFlat κ₁ (psiT A k n) 1, streamFlat κ₁ (psiT A k n) 2] := by
  funext slot ξ θ
  fin_cases slot <;> simp [velP, streamFlat, trialDx, trialDt, pt, ← mul_assoc]
  · rw [show ((Real.sqrt (rotKappa 1) : ℝ) : ℂ) = sk from rfl, inv_mul_cancel₀ sk_ne_zero, one_mul]
  · rw [show ((Real.sqrt (rotKappa 1) : ℝ) : ℂ) = sk from rfl, inv_mul_cancel₀ sk_ne_zero, one_mul]

lemma goodF_curlP_trial : GoodF (curlP progField (trialLap A k n)) :=
  goodF_curlP loc_f0 (good_trialLap A k n)

lemma goodF_velP_trial : GoodF (velP (trialDx A k n) (trialDt A k n)) :=
  goodF_velP (good_trialDx A k n) (good_trialDt A k n)

lemma fl2_streamFlat : FL2 (streamFlat κ₁ (psiT A k n)) := by
  have hc := (goodF_curlP_trial A k n).fl2.1
  have hv := ((goodF_velP_trial A k n).smul sk).fl2.2
  rw [curlP_trial, curlFn_curlHalf] at hc
  rw [velP_trial, smul_smul, mul_inv_cancel₀ sk_ne_zero, one_smul, velFn_velHalf] at hv
  exact ⟨hc, hv⟩

lemma em_trialV : VK.em κ₁ (trialV A k n) = flatFeature (streamFlat κ₁ (psiT A k n)) :=
  trialV_em A k.isLt n.isLt

/-- **The curl piece represents 𝒦**: em†(e^{−ξ} lap, 0, 0) = 𝒦 V. -/
theorem emAdj_curlP : emAdj (flatFeature (curlP progField (trialLap A k n))) =
    VK.gradOp κ₁ (trialV A k n) := by
  rw [curlP_trial]
  exact emAdj_curlHalf (fl2_streamFlat A k n) (em_trialV A k n)

/-- **The velocity piece represents √κ 𝒩**: em†(0, ψ_ξ, ψ_θ) = √κ 𝒩 V. -/
theorem emAdj_velP : emAdj (flatFeature (velP (trialDx A k n) (trialDt A k n))) =
    sk • VK.massOp κ₁ (trialV A k n) := by
  have hh : FL2 ![0, streamFlat κ₁ (psiT A k n) 1, streamFlat κ₁ (psiT A k n) 2] := by
    have h := ((goodF_velP_trial A k n).smul sk).fl2
    rwa [velP_trial, smul_smul, mul_inv_cancel₀ sk_ne_zero, one_smul] at h
  rw [velP_trial, flatFeature_smul _ hh, map_smul,
    emAdj_velHalf (fl2_streamFlat A k n) (em_trialV A k n), smul_smul, ← sk_mul_sk, ← mul_assoc,
    inv_mul_cancel₀ sk_ne_zero, one_mul]

end Trial

/-! ## 5. The per-term identity -/

/-- The transport block of side `k`: `T` on the direct side, `T†` on the adjoint side. -/
def sideOp (k : Fin 2) (T : VK.E₁ →L[ℂ] VK.E₁) : VK.E₁ →L[ℂ] VK.E₁ :=
  if k = 1 then ContinuousLinearMap.adjoint T else T

/-- The operator of shift `s` on side `k` (`T₀` the transport block at λ_c, `T₁` its first Taylor
coefficient in `s = (λ − λ_c)/H0`):
(0,0): 𝒦 + ν 𝒩 + λ_c T₀;  (1,0): η 𝒦 + H0 ν₁ 𝒩 + λ_c T₁;  (0,1): T0 𝒩;  (2,0): η² 𝒦
(η = −H0/λ_c; on the adjoint side ν, ν₁ conjugated and T₀, T₁ replaced by their adjoints). -/
def opTerm (k : Fin 2) (T₀ T₁ : VK.E₁ →L[ℂ] VK.E₁) : Fin 4 → (VK.E₁ →L[ℂ] VK.E₁)
  | 0 => VK.gradOp κ₁ + nuS (decide (k = 1)) • VK.massOp κ₁ + (LC : ℂ) • sideOp k T₀
  | 1 => eta • VK.gradOp κ₁ + ((H0 : ℂ) * slopeS (decide (k = 1))) • VK.massOp κ₁ +
      (LC : ℂ) • sideOp k T₁
  | 2 => (T0 : ℂ) • VK.massOp κ₁
  | 3 => eta ^ 2 • VK.gradOp κ₁

/-- **BLOCKED** (H/Q orthogonality, spec item 4): for every `u ∈ V_κ` the auxiliary triple
`(e^{ξ} H, (H_ξ − Q_θ)/√κ, (H_θ + Q_ξ)/√κ)` of each trial pairs to zero with `em u`. Reason: needs the
integration by parts in Ω for a Lipschitz test field against `H ∘ log` (Lipschitz, compactly supported) and
the odd extension of `Q ∘ log` (continuous because `Q = 0` on the axes), with the chain rule for the a.e.
derivatives through `log`; not formalised in this round. -/
def HQOrth (A : TrialData.TrialArchive) : Prop :=
  ∀ (k : Fin 2) (n : Fin 6) (u : VK.E₁),
    inner ℂ (VK.em κ₁ u) (flatFeature (hqP progField (archiveH A k n) (archiveQ A k n))) = 0

/-- **BLOCKED** (convection representers, spec item 4, orders (0,0) and (1,0)): the convection triple of
trial `n` on side `k` at order `o` represents `λ_c T_o V` (direct) or `λ_c T_o† V` (adjoint), with
`T₀ = 𝒯(e₁ + C(λ_c))` and `T₁` the transport operator of `H0 ∂_λ C|_{λ_c}`. Reason: needs the base velocity
and vorticity of `baseStream` in flat variables (`f₂ … f₁₁` as derivatives of `baseFlat`), the conformal
change of variables of the transport form `−∫ ∇ū : (b ⊗ v + v ⊗ b)`, the removal of the gradient
`∇(b · v)` against div-free `u`, and the identification of `T₁`; not formalised in this round. -/
def ConvRep (A : TrialData.TrialArchive) (T₀ T₁ : VK.E₁ →L[ℂ] VK.E₁) : Prop :=
  ∀ (k : Fin 2) (n : Fin 6) (o : Fin 2) (u : VK.E₁),
    inner ℂ (VK.em κ₁ u) (flatFeature (convP progField (decide (k = 1)) o (trialLap A k n)
        (trialDx A k n) (trialDt A k n))) =
      inner ℂ u ((LC : ℂ) • sideOp k (if o = 0 then T₀ else T₁) (trialV A k n))

lemma emAdj_eq_of {X : VK.Feature} {y : VK.E₁} (h : ∀ u, inner ℂ (VK.em κ₁ u) X = inner ℂ u y) :
    emAdj X = y :=
  ext_inner_left ℂ fun u => by rw [inner_emAdj, h]

section Term
variable (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6)

/-- The stress term of trial `n`, shift `s`, side `k`, as a flat triple. -/
abbrev termT (s : Fin 4) : Flat :=
  termFlat progField (decide (k = 1)) (trialLap A k n) (trialDx A k n) (trialDt A k n)
    (archiveH A k n) (archiveQ A k n) s

lemma termT_eq (s : Fin 4) : termT A k n s = fun slot ξ θ => stressTerm A k n s slot ξ θ := by
  funext slot ξ θ
  exact (congrFun (congrFun (stressTerm_eq A k n s slot) ξ) θ).symm

lemma goodF_termT (hb : BaseLocOpen) (s : Fin 4) : GoodF (termT A k n s) := by
  intro slot
  rw [termT_eq]
  exact good_stressTerm (baseLoc_of_open hb) A k n s slot

lemma goodF_hq : GoodF (hqP progField (archiveH A k n) (archiveQ A k n)) :=
  goodF_hqP loc_f1 (good_H A k n) (good_HDξ A k n) (good_HDθ A k n) (good_QDξ A k n)
    (good_QDθ A k n)

lemma goodF_conv (hb : BaseLocOpen) (o : ℕ) (ho : o < 2) :
    GoodF (convP progField (decide (k = 1)) o (trialLap A k n) (trialDx A k n) (trialDt A k n)) :=
  goodF_convP _ (fun m hm => loc_field (baseLoc_of_open hb) m hm) o ho (good_trialLap A k n)
    (good_trialDx A k n) (good_trialDt A k n)

variable {T₀ T₁ : VK.E₁ →L[ℂ] VK.E₁}

lemma emAdj_hq (hHQ : HQOrth A) : emAdj (flatFeature (hqP progField (archiveH A k n) (archiveQ A k n))) = 0 :=
  emAdj_eq_of fun u => by rw [hHQ k n u, inner_zero_right]

lemma emAdj_conv (hC : ConvRep A T₀ T₁) (o : Fin 2) :
    emAdj (flatFeature (convP progField (decide (k = 1)) o (trialLap A k n) (trialDx A k n)
      (trialDt A k n))) = (LC : ℂ) • sideOp k (if o = 0 then T₀ else T₁) (trialV A k n) :=
  emAdj_eq_of fun u => hC k n o u

/-- **The per-term identity**: em† of the stress term of trial `n`, shift `s`, side `k` is
`opTerm k T₀ T₁ s` applied to the trial field `V k n` (given the BLOCKED `HQOrth`, `ConvRep` and
`BaseLocOpen`). -/
theorem emAdj_termT (hb : BaseLocOpen) (hHQ : HQOrth A) (hC : ConvRep A T₀ T₁) (s : Fin 4) :
    emAdj (flatFeature (termT A k n s)) = opTerm k T₀ T₁ s (trialV A k n) := by
  have hc := (goodF_curlP_trial A k n)
  have hv := (goodF_velP_trial A k n)
  have hq := goodF_hq A k n
  have h0 := goodF_conv A k n hb 0 (by norm_num)
  have h1 := goodF_conv A k n hb 1 (by norm_num)
  have e0 := emAdj_conv A k n hC 0
  have e1 := emAdj_conv A k n hC 1
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false] at e0 e1
  fin_cases s
  · simp only [termT, Fin.zero_eta, termFlat_0]
    rw [flatFeature_add ((hc.add (hv.smul _)).add hq).fl2 h0.fl2,
      flatFeature_add (hc.add (hv.smul _)).fl2 hq.fl2, flatFeature_add hc.fl2 (hv.smul _).fl2,
      flatFeature_smul _ hv.fl2]
    simp only [map_add, map_smul]
    rw [emAdj_curlP, emAdj_velP, emAdj_hq A k n hHQ, e0, smul_smul, div_mul_cancel₀ _ sk_ne_zero]
    simp only [opTerm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, add_zero]
  · simp only [termT, Fin.mk_one, termFlat_1]
    rw [flatFeature_add ((hc.smul _).add (hv.smul _)).fl2 h1.fl2,
      flatFeature_add (hc.smul _).fl2 (hv.smul _).fl2, flatFeature_smul _ hc.fl2,
      flatFeature_smul _ hv.fl2]
    simp only [map_add, map_smul]
    rw [emAdj_curlP, emAdj_velP, e1, smul_smul, div_mul_cancel₀ _ sk_ne_zero]
    simp only [opTerm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  · simp only [termT]
    rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, termFlat_2, flatFeature_smul _ hv.fl2,
      map_smul, emAdj_velP, smul_smul, div_mul_cancel₀ _ sk_ne_zero]
    simp only [opTerm, ContinuousLinearMap.smul_apply]
  · simp only [termT]
    rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl, termFlat_3, flatFeature_smul _ hc.fl2,
      map_smul, emAdj_curlP]
    simp only [opTerm, ContinuousLinearMap.smul_apply]

end Term

/-! ## 6. Assembly: the polynomial part of the pencil is `Σ monoC • stressRep` -/

open JetData (monoC)

/-- The monomial of shift `sh`: `s^a t^b` with `(a, b) = shiftDeg sh`. -/
def shM (s t : ℂ) (sh : Fin 4) : ℂ := s ^ (shiftDeg sh).1 * t ^ (shiftDeg sh).2

/-- The index `i < 13` of the bidegree `degree n + shiftDeg sh`. -/
def tgt (n : Fin 6) (sh : Fin 4) : ℕ :=
  ![![0, 1, 2, 3], ![1, 3, 4, 6], ![2, 4, 5, 7], ![3, 6, 7, 10], ![4, 7, 8, 11], ![5, 8, 9, 12]] n sh

lemma tgt_spec : ∀ (n : Fin 6) (sh : Fin 4) (i : Fin 13),
    (JetData.degree n + shiftDeg sh = JetData.degree i ↔ (i : ℕ) = tgt n sh) := by decide

lemma tgt_lt : ∀ (n : Fin 6) (sh : Fin 4), tgt n sh < 13 := by decide

lemma tgt_deg : ∀ (n : Fin 6) (sh : Fin 4),
    JetData.degree (tgt n sh) = JetData.degree n + shiftDeg sh := by decide

lemma monoC_tgt (s t : ℂ) (n : Fin 6) (sh : Fin 4) :
    monoC s t (tgt n sh) = monoC s t n * shM s t sh := by
  rw [JetData.monoC, JetData.monoC, shM, tgt_deg, Prod.fst_add, Prod.snd_add, pow_add, pow_add]
  ring

lemma sum_range13 (c : ℕ → ℂ) (X : VK.E₁) (n : Fin 6) (sh : Fin 4) :
    ∑ i ∈ Finset.range 13,
      (if JetData.degree n + shiftDeg sh = JetData.degree i then c i • X else 0) =
      c (tgt n sh) • X := by
  rw [Finset.sum_eq_single (tgt n sh)]
  · rw [if_pos (tgt_deg n sh).symm]
  · intro i hi hne
    rw [if_neg]
    intro h
    exact hne ((tgt_spec n sh ⟨i, Finset.mem_range.1 hi⟩).1 h)
  · intro h
    exact absurd (Finset.mem_range.2 (tgt_lt n sh)) h

lemma GoodF.sum {ι : Type*} (s : Finset ι) (F : ι → Flat) (h : ∀ i ∈ s, GoodF (F i)) :
    GoodF (∑ i ∈ s, F i) := by
  intro slot
  have e : (∑ i ∈ s, F i) slot = fun ξ θ => ∑ i ∈ s, F i slot ξ θ := by
    funext ξ θ; simp [Finset.sum_apply]
  rw [e]
  exact Good.sum s (fun i => F i slot) fun i hi => h i hi slot

section Assembly
variable (A : TrialData.TrialArchive) {T₀ T₁ : VK.E₁ →L[ℂ] VK.E₁}

lemma stressFlat_eq (k : Fin 2) {i : ℕ} (hi : i < 13) :
    stressFlat A k i = ∑ n : Fin 6, ∑ sh ∈ Finset.univ.filter
      (fun sh : Fin 4 => JetData.degree n + shiftDeg sh = JetData.degree i), termT A k n sh := by
  funext slot ξ θ
  simp only [stressFlat, if_pos hi, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun sh _ => ?_
  split_ifs
  · rw [termT_eq]
  · rfl

lemma emAdj_stressFlat (hb : BaseLocOpen) (hHQ : HQOrth A) (hC : ConvRep A T₀ T₁) (k : Fin 2)
    {i : ℕ} (hi : i < 13) :
    emAdj (flatFeature (stressFlat A k i)) = ∑ n : Fin 6, ∑ sh ∈ Finset.univ.filter
      (fun sh : Fin 4 => JetData.degree n + shiftDeg sh = JetData.degree i),
        opTerm k T₀ T₁ sh (trialV A k n) := by
  rw [stressFlat_eq A k hi,
    flatFeature_sum _ _ (fun n _ => GoodF.sum _ _ fun sh _ => goodF_termT A k n hb sh), map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [flatFeature_sum _ _ (fun sh _ => goodF_termT A k n hb sh), map_sum]
  exact Finset.sum_congr rfl fun sh _ => emAdj_termT A k n hb hHQ hC sh

/-- **The polynomial part of the pencil on side `k`**:
`Σ_{n<6} monoC s t n • Σ_{shifts} s^a t^b • opTerm k T₀ T₁ sh (V k n)`
(direct side: `(𝒦 + ν𝒩 + λ_c T₀) + s(η𝒦 + H0 ν₁ 𝒩 + λ_c T₁) + t T0 𝒩 + s² η² 𝒦` applied to `U t`). -/
def polySide (T₀ T₁ : VK.E₁ →L[ℂ] VK.E₁) (k : Fin 2) (s t : ℂ) : VK.E₁ :=
  ∑ n : Fin 6, monoC s t n • ∑ sh : Fin 4, shM s t sh • opTerm k T₀ T₁ sh (trialV A k n)

theorem polySide_eq (hb : BaseLocOpen) (hHQ : HQOrth A) (hC : ConvRep A T₀ T₁) (k : Fin 2)
    (s t : ℂ) :
    polySide A T₀ T₁ k s t =
      ∑ i ∈ Finset.range 13, monoC s t i • emAdj (flatFeature (stressFlat A k i)) := by
  have h : ∀ i ∈ Finset.range 13, monoC s t i • emAdj (flatFeature (stressFlat A k i)) =
      ∑ n : Fin 6, ∑ sh : Fin 4, (if JetData.degree n + shiftDeg sh = JetData.degree i then
        monoC s t i • opTerm k T₀ T₁ sh (trialV A k n) else 0) := by
    intro i hi
    rw [emAdj_stressFlat A hb hHQ hC k (Finset.mem_range.1 hi), Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.smul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun sh _ => ?_
  rw [sum_range13 (fun i => monoC s t i), monoC_tgt, smul_smul]

lemma rT_zero (i : ℕ) : rT A 0 i = flatFeature (stressFlat A 0 i) := by simp [rT]

lemma rT_one (i : ℕ) : rT A 1 i = flatFeature (stressFlat A 1 i) := by simp [rT]

/-- **Representer identity, direct side**: the polynomial part of the pencil applied to the trial
polynomial is `Σ_{i<13} monoC s t i • stressRep em rT 0 i`, for all `s, t`. -/
theorem polySide_direct (hb : BaseLocOpen) (hHQ : HQOrth A) (hC : ConvRep A T₀ T₁) (s t : ℂ) :
    polySide A T₀ T₁ 0 s t =
      ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em κ₁) (rT A) 0 i := by
  rw [polySide_eq A hb hHQ hC 0 s t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stressRep, rT_zero]

/-- **Representer identity, adjoint side**. -/
theorem polySide_adjoint (hb : BaseLocOpen) (hHQ : HQOrth A) (hC : ConvRep A T₀ T₁) (s t : ℂ) :
    polySide A T₀ T₁ 1 s t =
      ∑ i ∈ Finset.range 13, monoC s t i • stressRep (VK.em κ₁) (rT A) 1 i := by
  rw [polySide_eq A hb hHQ hC 1 s t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stressRep, rT_one]

end Assembly

/-! ## 7. What is left: the pencil minus its polynomial part -/

/-- The remainder of `λ_c/z` beyond its quadratic Taylor polynomial in `s = (z − λ_c)/H0`:
`λ_c/z − (1 + η s + η² s²)` (`= −(H0 s/λ_c)³/(1 + H0 s/λ_c)`, η = −H0/λ_c). -/
def rK (z : ℂ) : ℂ := (LC : ℂ) / z - (1 + eta * ((z - LC) / H0) + eta ^ 2 * ((z - LC) / H0) ^ 2)

lemma H0_ne_zero : (H0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num [H0])

lemma conj_eta : conj eta = eta := by simp [eta, map_div₀]

lemma adjoint_gradOp : ContinuousLinearMap.adjoint (VK.gradOp κ₁) = VK.gradOp κ₁ := by
  rw [VK.gradOp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

lemma adjoint_massOp : ContinuousLinearMap.adjoint (VK.massOp κ₁) = VK.massOp κ₁ := by
  rw [VK.massOp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

section Remainder
variable (A : TrialData.TrialArchive) {T₀ T₁ : VK.E₁ →L[ℂ] VK.E₁}

lemma polySide_expand (k : Fin 2) (s t : ℂ) :
    polySide A T₀ T₁ k s t = ∑ n : Fin 6, monoC s t n • (opTerm k T₀ T₁ 0 (trialV A k n) +
      s • opTerm k T₀ T₁ 1 (trialV A k n) + t • opTerm k T₀ T₁ 2 (trialV A k n) +
      s ^ 2 • opTerm k T₀ T₁ 3 (trialV A k n)) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  simp [Fin.sum_univ_four, shM, shiftDeg]

/-- **The direct stress clause reduces to the Taylor remainder.** For every transport block `W`, every
complex `z` and `t`, with `s = (z − λ_c)/H0` and the pencil `A = pencilAt (trialV TA) z W`:
`A.op t (A.U t) − Σ_{i<13} monoC s t i • stressRep em rT 0 i
   = Σ_{n<6} monoC s t n • (rK z • 𝒦 V₀ₙ + λ_c (W − T₀ − s T₁) V₀ₙ)`,
given the BLOCKED `HQOrth`, `ConvRep` (and `BaseLocOpen`, being discharged). -/
theorem pencil_sub_stress_direct (hb : BaseLocOpen) (hHQ : HQOrth A) (hC : ConvRep A T₀ T₁)
    (W : VK.E₁ →L[ℂ] VK.E₁) (z t : ℂ) :
    (VK.pencilAt (trialV A) z W).op t ((VK.pencilAt (trialV A) z W).U t) -
        ∑ i ∈ Finset.range 13, monoC ((z - LC) / H0) t i • stressRep (VK.em κ₁) (rT A) 0 i =
      ∑ n : Fin 6, monoC ((z - LC) / H0) t n • (rK z • VK.gradOp κ₁ (trialV A 0 n) +
        (LC : ℂ) • (W - T₀ - ((z - LC) / H0) • T₁) (trialV A 0 n)) := by
  rw [← polySide_direct A hb hHQ hC, polySide_expand]
  simp only [StreamPencil.op, VK.pencilAt, VK.trialU]
  rw [Finset.sum_range (fun j => monoC ((z - LC) / H0) t j • trialV A 0 j), map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ← smul_sub]
  congr 1
  set s := (z - LC) / H0 with hs
  have hz : z = LC + H0 * s := by
    rw [hs, mul_div_assoc', mul_div_cancel_left₀ _ H0_ne_zero]; ring
  simp only [rK, ← hs]
  clear_value s
  subst hz
  simp only [opTerm, sideOp, VK.pencilL, VK.pencilM, nuS, slopeS, Fin.isValue, zero_ne_one,
    Fin.val_zero,
    decide_false, if_false, Bool.false_eq_true, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
  module

/-- **The adjoint stress clause reduces to the Taylor remainder.** -/
theorem pencil_sub_stress_adjoint (hb : BaseLocOpen) (hHQ : HQOrth A) (hC : ConvRep A T₀ T₁)
    (W : VK.E₁ →L[ℂ] VK.E₁) (z t : ℂ) :
    ContinuousLinearMap.adjoint ((VK.pencilAt (trialV A) z W).op t)
        ((VK.pencilAt (trialV A) z W).Z (star t)) -
        ∑ i ∈ Finset.range 13,
          monoC (star ((z - LC) / H0)) (star t) i • stressRep (VK.em κ₁) (rT A) 1 i =
      ∑ n : Fin 6, monoC (star ((z - LC) / H0)) (star t) n •
        (conj (rK z) • VK.gradOp κ₁ (trialV A 1 n) +
          (LC : ℂ) • (ContinuousLinearMap.adjoint W - ContinuousLinearMap.adjoint T₀ -
            star ((z - LC) / H0) • ContinuousLinearMap.adjoint T₁) (trialV A 1 n)) := by
  rw [← polySide_adjoint A hb hHQ hC, polySide_expand]
  simp only [StreamPencil.op, VK.pencilAt, VK.trialZ]
  rw [Finset.sum_range (fun j => monoC (star ((z - LC) / H0)) (star t) j • trialV A 1 j),
    map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ← smul_sub]
  congr 1
  set s := (z - LC) / H0 with hs
  have hz : z = LC + H0 * s := by
    rw [hs, mul_div_assoc', mul_div_cancel_left₀ _ H0_ne_zero]; ring
  simp only [rK, ← hs]
  clear_value s
  subst hz
  simp only [opTerm, sideOp, VK.pencilL, VK.pencilM, nuS, slopeS, Fin.isValue, decide_true,
    Fin.val_one,
    if_true, map_add, map_smulₛₗ, adjoint_gradOp, adjoint_massOp, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, map_sub, map_mul, map_pow,
    map_one, conj_eta, Complex.conj_ofReal, Complex.star_def]
  module

end Remainder

/-! ## 8. The BLOCKED hypotheses need only test fields; control -/

/-- `HQOrth` from its statement on the trial fields `toVκ w`, `w : TestSol κ` (density; both sides are
continuous in `u`). -/
theorem hqOrth_of_test (A : TrialData.TrialArchive)
    (h : ∀ (k : Fin 2) (n : Fin 6) (w : VK.TestSol κ₁),
      inner ℂ (VK.em κ₁ (VK.toVκ κ₁ w))
        (flatFeature (hqP progField (archiveH A k n) (archiveQ A k n))) = 0) : HQOrth A := by
  intro k n u
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((VK.em κ₁).continuous.inner continuous_const) continuous_const
  | ih w => exact h k n w

/-- `ConvRep` from its statement on the trial fields. -/
theorem convRep_of_test (A : TrialData.TrialArchive) {T₀ T₁ : VK.E₁ →L[ℂ] VK.E₁}
    (h : ∀ (k : Fin 2) (n : Fin 6) (o : Fin 2) (w : VK.TestSol κ₁),
      inner ℂ (VK.em κ₁ (VK.toVκ κ₁ w)) (flatFeature (convP progField (decide (k = 1)) o
          (trialLap A k n) (trialDx A k n) (trialDt A k n))) =
        inner ℂ (VK.toVκ κ₁ w) ((LC : ℂ) • sideOp k (if o = 0 then T₀ else T₁) (trialV A k n))) :
    ConvRep A T₀ T₁ := by
  intro k n o u
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (VK.em κ₁).continuous continuous_const)
      (Continuous.inner (𝕜 := ℂ) continuous_id continuous_const)
  | ih w => exact h k n o w

/-- Control that must fail: the (2,0) shift of trial order (1,0) is monomial 6 = (3,0), not 3. -/
theorem ctrl_tgt : tgt 1 3 ≠ 3 := by decide

/-- Control that must fail: the Taylor remainder of `λ_c/z` is not identically zero (at `z = 2λ_c`). -/
theorem ctrl_rK : rK (2 * LC) ≠ 0 := by
  have hL : (LC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num [LC])
  have e : rK (2 * LC) = 1 / 2 - (1 + eta * (LC / H0) + eta ^ 2 * (LC / H0) ^ 2) := by
    rw [rK]; field_simp; ring
  have he : eta * (LC / H0) = -1 := by
    rw [eta]; field_simp; rw [div_self H0_ne_zero]
  rw [e, show eta ^ 2 * (LC / H0) ^ 2 = (eta * (LC / H0)) ^ 2 by ring, he]
  norm_num

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.flatFeature_sum
#print axioms Karman.Wake.Stress.emAdj_curlHalf
#print axioms Karman.Wake.Stress.emAdj_velHalf
#print axioms Karman.Wake.Stress.emAdj_curlP
#print axioms Karman.Wake.Stress.emAdj_velP
#print axioms Karman.Wake.Stress.emAdj_termT
#print axioms Karman.Wake.Stress.polySide_direct
#print axioms Karman.Wake.Stress.polySide_adjoint
#print axioms Karman.Wake.Stress.pencil_sub_stress_direct
#print axioms Karman.Wake.Stress.pencil_sub_stress_adjoint
#print axioms Karman.Wake.Stress.hqOrth_of_test
#print axioms Karman.Wake.Stress.convRep_of_test
#print axioms Karman.Wake.Stress.ctrl_tgt
#print axioms Karman.Wake.Stress.ctrl_rK
