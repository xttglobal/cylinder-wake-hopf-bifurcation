import Karman.SepCentreRepIBP

/-! # The representer of the centre operator on a stream field (Module A)

`notes/lean/factorisation/stream-briefs.md`, Module A. For a stream Ψ with `h : StreamHyp Ψ c₀ ξL`, κ > 0,
v = `VK.toVκ κ (streamField Ψ c₀ ξL h κ)` and a real ω, the half-strip triple

  `centreFlat κ ω Ψ = gradFlat Ψ + massFlat κ ω Ψ + transFlat κ Ψ`
    = `(e^{−ξ}ΔΨ, 0, 0) + (0, (iω/√κ)Ψ_ξ, (iω/√κ)Ψ_θ)`
      `+ (0, (λ_c/√κ)(f₃ΔΨ + f₄Ψ_θ), −(λ_c/√κ)(f₂ΔΨ + f₄Ψ_ξ))`,

f₂, f₃, f₄ = `fieldAt LC 2, 3, 4` = e^{−2ξ}(Ψb_ξ, Ψb_θ, ΔΨb) of the base stream at λ_c, all at ξ + iθ, satisfies
for every u ∈ V_κ (inner product conjugate-linear in the first slot):

* `centreFlat_rep_even` (Ψ(w̄) = Ψ(w)):
  ⟪em u, flatFeature (centreFlat κ ω Ψ)⟫ = ⟪u, (𝒦 + (iω)𝒩 + λ_c 𝒯(e₁ + C(λ_c))) v⟫;
* `centreFlat_rep_odd` (Ψ(w̄) = −Ψ(w)): the same with `flatFeatureO`.

Each of the three triples has its own identity (`gradFlat_rep_*`, `massFlat_rep_*`, `transFlat_rep_*`). The
proof is parity-free on the full strip (`centre_full`); the parity enters only through the extension
(`evenExt_centreFlat`, `oddExt_centreFlat`). `transFlat_rot`: at κ = `rotKappa 1`, `transFlat` is the direct
order-0 convection triple `convP (fieldAt LC) false 0` of `StressColumns`/`ConvCart`.

No hypothesis is BLOCKED: the base transport field enters through its global bounded Lipschitz representative
`centreField λ_c` (`BaseLipGlobal`, with the knot facts of `BaseKnotFacts`).
Control: `controls/SepCentreRepFail.lean`.
-/

noncomputable section
namespace Karman.Wake
namespace SepRep
open MeasureTheory Set Filter
open Karman.Wake.Stress
open scoped ComplexConjugate Real

/-! ## 1. The three triples and the centre triple -/

/-- The gradient triple `(e^{−ξ}ΔΨ, 0, 0)`. -/
def gradFlat (Ψ : ℂ → ℂ) : Flat :=
  ![fun ξ θ => ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ θ), 0, 0]

/-- The mass coefficient `iω/√κ`. -/
def massCoef (κ ω : ℝ) : ℂ := (ω : ℂ) * Complex.I / ((Real.sqrt κ : ℝ) : ℂ)

/-- The mass triple `(0, (iω/√κ)Ψ_ξ, (iω/√κ)Ψ_θ)`. -/
def massFlat (κ ω : ℝ) (Ψ : ℂ → ℂ) : Flat :=
  ![0, fun ξ θ => massCoef κ ω * dξ Ψ (pt ξ θ), fun ξ θ => massCoef κ ω * dθ Ψ (pt ξ θ)]

/-- **The centre triple.** -/
def centreFlat (κ ω : ℝ) (Ψ : ℂ → ℂ) : Flat := gradFlat Ψ + massFlat κ ω Ψ + transFlat κ Ψ

/-- At κ = `rotKappa 1` the transport triple is the direct order-0 convection triple of `ConvCart`. -/
lemma transFlat_rot (Ψ : ℂ → ℂ) : transFlat (rotKappa 1) Ψ =
    convP (fieldAt LC) false 0 (fun ξ θ => lapLP Ψ (pt ξ θ)) (fun ξ θ => dξ Ψ (pt ξ θ))
      (fun ξ θ => dθ Ψ (pt ξ θ)) := by
  funext s ξ θ
  fin_cases s <;> rfl

lemma massCoef_eq (κ ω : ℝ) [Fact (0 < κ)] :
    massCoef κ ω = ((ω : ℂ) * Complex.I / (κ : ℂ)) * ((Real.sqrt κ : ℝ) : ℂ) := by
  have hs : ((Real.sqrt κ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Fact.out : 0 < κ)).ne'
  have hk : ((Real.sqrt κ : ℝ) : ℂ) * ((Real.sqrt κ : ℝ) : ℂ) = (κ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (Fact.out : 0 < κ))]
  rw [massCoef, ← hk, div_mul_eq_mul_div, mul_div_mul_right _ _ hs]

/-- The full-strip centre triple. -/
def centreFull (κ ω : ℝ) (Ψ : ℂ → ℂ) : Flat :=
  ![streamFull κ Ψ 0, 0, 0] + ((ω : ℂ) * Complex.I / (κ : ℂ)) • ![0, streamFull κ Ψ 1, streamFull κ Ψ 2] +
    transFull κ Ψ

/-! ## 2. The extensions -/

lemma flatEvenExt_add' (F G : Flat) : flatEvenExt (F + G) = flatEvenExt F + flatEvenExt G := by
  funext s ξ θ; fin_cases s <;> simp [flatEvenExt, mul_add]

lemma flatOddExt_add' (F G : Flat) : flatOddExt (F + G) = flatOddExt F + flatOddExt G := by
  funext s ξ θ; fin_cases s <;> simp [flatOddExt, mul_add]

section Even
variable {Ψ : ℂ → ℂ} (he : ∀ w, Ψ (conj w) = Ψ w)
include he

theorem evenExt_gradFlat (κ : ℝ) : flatEvenExt (gradFlat Ψ) = ![streamFull κ Ψ 0, 0, 0] := by
  have hl : ∀ w, lapLP Ψ (conj w) = 1 * lapLP Ψ w := fun w => by rw [lapLP_conj he, one_mul]
  funext s ξ θ
  fin_cases s
  · show ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ |θ|) = ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ θ)
    rw [at_abs hl, ite_self, one_mul]
  · rfl
  · show sgnR θ * (0 : ℂ) = 0
    rw [mul_zero]

theorem evenExt_massFlat (κ ω : ℝ) [Fact (0 < κ)] :
    flatEvenExt (massFlat κ ω Ψ) =
      ((ω : ℂ) * Complex.I / (κ : ℂ)) • ![0, streamFull κ Ψ 1, streamFull κ Ψ 2] := by
  have hx : ∀ w, dξ Ψ (conj w) = 1 * dξ Ψ w := fun w => by rw [dξ_conj he, one_mul]
  have ht : ∀ w, dθ Ψ (conj w) = (-1) * dθ Ψ w := fun w => by rw [dθ_conj he]; ring
  funext s ξ θ
  fin_cases s
  · show (0 : ℂ) = ((ω : ℂ) * Complex.I / (κ : ℂ)) * 0
    rw [mul_zero]
  · show massCoef κ ω * dξ Ψ (pt ξ |θ|) =
      ((ω : ℂ) * Complex.I / (κ : ℂ)) * (((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ (pt ξ θ))
    rw [at_abs hx, ite_self, one_mul, massCoef_eq]
    ring
  · show sgnR θ * (massCoef κ ω * dθ Ψ (pt ξ |θ|)) =
      ((ω : ℂ) * Complex.I / (κ : ℂ)) * (((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ (pt ξ θ))
    rw [at_abs ht, sgnR_def, massCoef_eq]
    split_ifs <;> ring

theorem evenExt_centreFlat (κ ω : ℝ) [Fact (0 < κ)] :
    flatEvenExt (centreFlat κ ω Ψ) = centreFull κ ω Ψ := by
  rw [centreFlat, flatEvenExt_add', flatEvenExt_add', evenExt_gradFlat he κ, evenExt_massFlat he κ ω,
    evenExt_transFlat he κ]
  rfl

end Even

section Odd
variable {Ψ : ℂ → ℂ} (ho : ∀ w, Ψ (conj w) = -Ψ w)
include ho

theorem oddExt_gradFlat (κ : ℝ) : flatOddExt (gradFlat Ψ) = ![streamFull κ Ψ 0, 0, 0] := by
  have hl : ∀ w, lapLP Ψ (conj w) = (-1) * lapLP Ψ w := fun w => by rw [lapLP_conj_odd ho]; ring
  funext s ξ θ
  fin_cases s
  · show sgnR θ * (((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ |θ|)) =
      ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ θ)
    rw [at_abs hl, sgnR_def]
    split_ifs <;> ring
  · show sgnR θ * (0 : ℂ) = 0
    rw [mul_zero]
  · rfl

theorem oddExt_massFlat (κ ω : ℝ) [Fact (0 < κ)] :
    flatOddExt (massFlat κ ω Ψ) =
      ((ω : ℂ) * Complex.I / (κ : ℂ)) • ![0, streamFull κ Ψ 1, streamFull κ Ψ 2] := by
  have hx : ∀ w, dξ Ψ (conj w) = (-1) * dξ Ψ w := fun w => by rw [dξ_conj_odd ho]; ring
  have ht : ∀ w, dθ Ψ (conj w) = 1 * dθ Ψ w := fun w => by rw [dθ_conj_odd ho, one_mul]
  funext s ξ θ
  fin_cases s
  · show sgnR θ * (0 : ℂ) = ((ω : ℂ) * Complex.I / (κ : ℂ)) * 0
    rw [mul_zero, mul_zero]
  · show sgnR θ * (massCoef κ ω * dξ Ψ (pt ξ |θ|)) =
      ((ω : ℂ) * Complex.I / (κ : ℂ)) * (((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ (pt ξ θ))
    rw [at_abs hx, sgnR_def, massCoef_eq]
    split_ifs <;> ring
  · show massCoef κ ω * dθ Ψ (pt ξ |θ|) =
      ((ω : ℂ) * Complex.I / (κ : ℂ)) * (((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ (pt ξ θ))
    rw [at_abs ht, ite_self, one_mul, massCoef_eq]
    ring

theorem oddExt_centreFlat (κ ω : ℝ) [Fact (0 < κ)] :
    flatOddExt (centreFlat κ ω Ψ) = centreFull κ ω Ψ := by
  rw [centreFlat, flatOddExt_add', flatOddExt_add', oddExt_gradFlat ho κ, oddExt_massFlat ho κ ω,
    oddExt_transFlat ho κ]
  rfl

end Odd

/-! ## 3. The identities on the full strip (no parity) -/

section Full
variable (κ ω : ℝ) [Fact (0 < κ)] {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
include h

theorem grad_full (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeatureFull ![streamFull κ Ψ 0, 0, 0]) =
      inner ℂ u (VK.gradOp κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) :=
  inner_em_curlHalf (fl2_streamFull h κ) (em_streamField_full h κ) u

theorem mass_full (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u)
        (flatFeatureFull (((ω : ℂ) * Complex.I / (κ : ℂ)) • ![0, streamFull κ Ψ 1, streamFull κ Ψ 2])) =
      inner ℂ u ((((ω : ℂ) * Complex.I) • VK.massOp κ) (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  have hk : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Fact.out : 0 < κ).ne'
  rw [flatFeatureFull_smul' _ (fl2Full_velHalf (fl2_streamFull h κ)), inner_smul_right,
    inner_em_velHalf (fl2_streamFull h κ) (em_streamField_full h κ) u,
    ContinuousLinearMap.smul_apply, inner_smul_right, ← mul_assoc, div_mul_cancel₀ _ hk]

theorem centre_full (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeatureFull (centreFull κ ω Ψ)) =
      inner ℂ u ((VK.gradOp κ + ((ω : ℂ) * Complex.I) • VK.massOp κ +
        (LC : ℂ) • Freq.baseTransportK κ LC) (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  have hF := fl2_streamFull h κ
  have h1 := fl2Full_curlHalf hF
  have h2 := fl2Full_smul' ((ω : ℂ) * Complex.I / (κ : ℂ)) (fl2Full_velHalf hF)
  rw [centreFull, flatFeatureFull_add' (fl2Full_add' h1 h2) (fl2_transFull κ h),
    flatFeatureFull_add' h1 h2, inner_add_right, inner_add_right, grad_full κ h u,
    mass_full κ ω h u, inner_em_trans κ h u]
  simp only [ContinuousLinearMap.add_apply, inner_add_right]

end Full

/-! ## 4. The main statements, both parities -/

section Main
variable (κ ω : ℝ) [Fact (0 < κ)] {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
include h

/-- **The centre representer, even streams.** -/
theorem centreFlat_rep_even (he : ∀ w, Ψ (conj w) = Ψ w) (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeature (centreFlat κ ω Ψ)) =
      inner ℂ u ((VK.gradOp κ + ((ω : ℂ) * Complex.I) • VK.massOp κ +
        (LC : ℂ) • Freq.baseTransportK κ LC) (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  rw [flatFeature_eq_full, evenExt_centreFlat he κ ω]
  exact centre_full κ ω h u

/-- **The centre representer, odd streams.** -/
theorem centreFlat_rep_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeatureO (centreFlat κ ω Ψ)) =
      inner ℂ u ((VK.gradOp κ + ((ω : ℂ) * Complex.I) • VK.massOp κ +
        (LC : ℂ) • Freq.baseTransportK κ LC) (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  rw [flatFeatureO, oddExt_centreFlat ho κ ω]
  exact centre_full κ ω h u

theorem gradFlat_rep_even (he : ∀ w, Ψ (conj w) = Ψ w) (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeature (gradFlat Ψ)) =
      inner ℂ u (VK.gradOp κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  rw [flatFeature_eq_full, evenExt_gradFlat he κ]
  exact grad_full κ h u

theorem gradFlat_rep_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeatureO (gradFlat Ψ)) =
      inner ℂ u (VK.gradOp κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  rw [flatFeatureO, oddExt_gradFlat ho κ]
  exact grad_full κ h u

theorem massFlat_rep_even (he : ∀ w, Ψ (conj w) = Ψ w) (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeature (massFlat κ ω Ψ)) =
      inner ℂ u ((((ω : ℂ) * Complex.I) • VK.massOp κ) (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  rw [flatFeature_eq_full, evenExt_massFlat he κ ω]
  exact mass_full κ ω h u

theorem massFlat_rep_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeatureO (massFlat κ ω Ψ)) =
      inner ℂ u ((((ω : ℂ) * Complex.I) • VK.massOp κ) (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  rw [flatFeatureO, oddExt_massFlat ho κ ω]
  exact mass_full κ ω h u

theorem transFlat_rep_even (he : ∀ w, Ψ (conj w) = Ψ w) (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeature (transFlat κ Ψ)) =
      inner ℂ u (((LC : ℂ) • Freq.baseTransportK κ LC) (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  rw [flatFeature_eq_full, evenExt_transFlat he κ]
  exact inner_em_trans κ h u

theorem transFlat_rep_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) (u : VK.Vκ κ) :
    inner ℂ (VK.em κ u) (flatFeatureO (transFlat κ Ψ)) =
      inner ℂ u (((LC : ℂ) • Freq.baseTransportK κ LC) (VK.toVκ κ (streamField Ψ c₀ ξL h κ))) := by
  rw [flatFeatureO, oddExt_transFlat ho κ]
  exact inner_em_trans κ h u

end Main

end SepRep
end Karman.Wake

#print axioms Karman.Wake.SepRep.transFlat_rot
#print axioms Karman.Wake.SepRep.centre_full
#print axioms Karman.Wake.SepRep.centreFlat_rep_even
#print axioms Karman.Wake.SepRep.centreFlat_rep_odd
#print axioms Karman.Wake.SepRep.gradFlat_rep_even
#print axioms Karman.Wake.SepRep.gradFlat_rep_odd
#print axioms Karman.Wake.SepRep.massFlat_rep_even
#print axioms Karman.Wake.SepRep.massFlat_rep_odd
#print axioms Karman.Wake.SepRep.transFlat_rep_even
#print axioms Karman.Wake.SepRep.transFlat_rep_odd
#print axioms Karman.Wake.SepRep.em_streamField_odd
