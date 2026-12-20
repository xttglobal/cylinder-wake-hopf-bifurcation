import Karman.StressRepId
import Karman.BaseVariation
import Karman.BaseHoloExt

/-! # The convection representers `ConvRep`: operators fixed, reduction to a Cartesian identity

`StressRepId` left `ConvRep A T₀ T₁` with `T₀, T₁` free. Here

* `T₀ = baseTransport LC = 𝒯(e₁ + C(λ_c))`;
* `convT₁ = H0 · (d/dλ) baseTransport λ |_{λ_c}`, the operator-norm derivative (it exists by
  `contDiffAt_baseTransport` and `baseHolo`); on trial fields it is the transport form of
  `H0 · ∂_λ (e₁ + C(λ))`, differentiated outside the integral.

`convRep_of_cart` proves `ConvRep A (baseTransport LC) convT₁` from one named hypothesis:

* `ConvCart A` (**BLOCKED**): the pairing of `em w` with the flat convection triple equals `λ_c` times the
  Cartesian transport form `−∫ Σ conj(∂ᵢ w_k)(bᵢ V_k + Vᵢ b_k)` (direct) or its conjugate with the roles of
  `w` and `V` exchanged (adjoint), for every Lipschitz trial field `w`. This is a statement about integrals
  only; no operator appears in it.
The operator side (`inner_transOp_toVκ`, the adjoint form `inner_adjoint_transOp_toVκ`, the derivative
`hasDerivAt_baseTransport`) is proved here.
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter
open scoped ComplexConjugate Real

/-- `T₁ = H0 · (d/dλ) 𝒯(e₁ + C(λ))|_{λ_c}`: the first Taylor coefficient of the base transport block in
`s = (λ − λ_c)/H0` (the derivative exists: `hasDerivAt_baseTransport`). -/
def convT₁ : VK.E₁ →L[ℂ] VK.E₁ := (H0 : ℂ) • deriv baseTransport LC

/-- λ ↦ `baseTransport λ` is differentiable at λ_c (operator norm), from `contDiffAt_baseTransport` and
`baseHolo`. -/
theorem hasDerivAt_baseTransport : HasDerivAt baseTransport (deriv baseTransport LC) LC := by
  obtain ⟨M, hM⟩ := baseHolo (l := LC) (R := 1) one_pos (by norm_num [LC])
  exact ((contDiffAt_baseTransport one_pos (by norm_num [LC]) hM).differentiableAt
    (by norm_num)).hasDerivAt

/-- The λ-derivative of a matrix element of the base transport block. -/
theorem hasDerivAt_inner_baseTransport (a c : VK.E₁) :
    HasDerivAt (fun l => inner ℂ a (baseTransport l c)) (inner ℂ a (deriv baseTransport LC c)) LC := by
  let g : (VK.E₁ →L[ℂ] VK.E₁) →L[ℂ] ℂ := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ VK.E₁ c)
  have h := (g.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt LC hasDerivAt_baseTransport
  exact h

/-- The trial `n` of side `k` as a Lipschitz trial field. -/
def trialSol (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) : VK.TestSol κ₁ :=
  streamField (trialPsi (A.coeff k n)) (A.coeff k n 0) TrialStream.ξL (trial_streamHyp _) κ₁

lemma trialV_sol (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) :
    trialV A k n = VK.toVκ κ₁ (trialSol A k n) :=
  trialV_eq A k.isLt n.isLt

/-- The Cartesian transport form `−∫ Σ_{i,j} conj(∂ᵢ w_j)(bᵢ v_j + vᵢ b_j)`. -/
def transForm (b : Point → Idx → ℝ) (v w : VK.TestSol κ₁) : ℂ :=
  -∫ x, ∑ i : Idx, ∑ j : Idx, conj (partialD i w.val x j) *
      ((b x i : ℂ) * v.val x j + v.val x i * (b x j : ℂ)) ∂dx

/-- The adjoint transport form on trial fields: `⟪w, 𝒯† v⟫ = conj ⟪v, 𝒯 w⟫`. -/
theorem inner_adjoint_transOp_toVκ (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ)
    (hB : ∀ x k, |b x k| ≤ B) (v w : VK.TestSol κ₁) :
    inner ℂ (VK.toVκ κ₁ w) (ContinuousLinearMap.adjoint (VK.transOp κ₁ b hb B hB) (VK.toVκ κ₁ v)) =
      conj (transForm b w v) := by
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, VK.inner_transOp_toVκ]
  rfl

/-- **BLOCKED** (flat-to-Cartesian identity of the convection triples). For every trial field `w`, the
pairing of `em w` with the flat convection triple of trial `n`, side `k` is
* order 0: `λ_c · transForm b V w` (direct) or `λ_c · conj (transForm b w V)` (adjoint), `b = e₁ + C(λ_c)`;
* order 1: `λ_c H0 · ∂_λ transForm (e₁ + C(λ)) V w |_{λ_c}` (direct), or `λ_c H0 · conj` of
  `∂_λ transForm (e₁ + C(λ)) w V |_{λ_c}` (adjoint),
`V` the trial. Reason: needs the chain rule from the flat derivatives `f₂ … f₁₁` (`deriv` of `baseFlat` in
`ξ, θ`, and in `λ` for `f₇ … f₁₁`, with differentiation in λ under the integral) to the Cartesian velocity and
vorticity of `baseStream`, the change of variables `x = e^{ξ + iθ}` with the fold `θ ↦ |θ|`, the 2-D
identities `(b·∇)v + (v·∇)b = ∇(b·v) + ω_v J b + ω_b J v` and `(b·∇)v − (v·∇)b = −∇^⊥ ∂(Ψ, ψ)/∂(x₁, x₂)`, and
integration by parts removing `∇(b·v)` against div-free `w` (`HQ.ibp_zero`). The signs were checked
symbolically (`notes/lean/convrep_signs.py`): they agree with `convTerm`. -/
def ConvCart (A : TrialData.TrialArchive) : Prop :=
  ∀ (k : Fin 2) (n : Fin 6) (o : Fin 2) (w : VK.TestSol κ₁),
    inner ℂ (VK.em κ₁ (VK.toVκ κ₁ w)) (flatFeature (convP progField (decide (k = 1)) o
        (trialLap A k n) (trialDx A k n) (trialDt A k n))) =
      if o = 0 then
        (LC : ℂ) * (if k = 1 then conj (transForm (transportField LC) w (trialSol A k n))
          else transForm (transportField LC) (trialSol A k n) w)
      else
        (LC : ℂ) * (H0 : ℂ) *
          (if k = 1 then conj (deriv (fun l => transForm (transportField l) w (trialSol A k n)) LC)
          else deriv (fun l => transForm (transportField l) (trialSol A k n) w) LC)

lemma inner_side_transOp (k : Fin 2) (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ)
    (hB : ∀ x k, |b x k| ≤ B) (v w : VK.TestSol κ₁) :
    inner ℂ (VK.toVκ κ₁ w) ((LC : ℂ) • sideOp k (VK.transOp κ₁ b hb B hB) (VK.toVκ κ₁ v)) =
      (LC : ℂ) * (if k = 1 then conj (transForm b w v) else transForm b v w) := by
  rw [inner_smul_right]
  congr 1
  by_cases hk : k = 1
  · rw [sideOp, if_pos hk, if_pos hk, inner_adjoint_transOp_toVκ]
  · rw [sideOp, if_neg hk, if_neg hk, VK.inner_transOp_toVκ]
    rfl

lemma transForm_eq (l : ℝ) (v w : VK.TestSol κ₁) :
    transForm (transportField l) v w = inner ℂ (VK.toVκ κ₁ w) (baseTransport l (VK.toVκ κ₁ v)) := by
  rw [baseTransport, VK.inner_transOp_toVκ]
  rfl

lemma deriv_transForm (v w : VK.TestSol κ₁) :
    deriv (fun l => transForm (transportField l) v w) LC =
      inner ℂ (VK.toVκ κ₁ w) (deriv baseTransport LC (VK.toVκ κ₁ v)) := by
  simp only [transForm_eq]
  exact (hasDerivAt_inner_baseTransport _ _).deriv

/-- **`ConvRep` with the operators fixed** (`T₀ = baseTransport LC`, `T₁ = convT₁`), from the BLOCKED
hypothesis `ConvCart A` (integrals only). -/
theorem convRep_of_cart (A : TrialData.TrialArchive) (hC : ConvCart A) :
    ConvRep A (baseTransport LC) convT₁ := by
  apply convRep_of_test
  intro k n o w
  rw [hC k n o w, trialV_sol]
  by_cases ho : o = 0
  · subst ho
    rw [if_pos rfl, if_pos rfl]
    exact (inner_side_transOp k _ (measurable_transportField LC) _ (transportField_le LC) _ _).symm
  · rw [if_neg ho, if_neg ho, inner_smul_right, mul_assoc]
    congr 1
    by_cases hk : k = 1
    · rw [if_pos hk, sideOp, if_pos hk, convT₁, map_smulₛₗ, ContinuousLinearMap.smul_apply,
        inner_smul_right, deriv_transForm, ContinuousLinearMap.adjoint_inner_right,
        ← inner_conj_symm, Complex.conj_ofReal, Complex.conj_conj]
    · rw [if_neg hk, sideOp, if_neg hk, convT₁, ContinuousLinearMap.smul_apply, inner_smul_right,
        deriv_transForm]

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.inner_adjoint_transOp_toVκ
#print axioms Karman.Wake.Stress.inner_side_transOp
#print axioms Karman.Wake.Stress.hasDerivAt_baseTransport
#print axioms Karman.Wake.Stress.deriv_transForm
#print axioms Karman.Wake.Stress.convRep_of_cart
