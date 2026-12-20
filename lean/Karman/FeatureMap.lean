import Karman.TransportMap
import Karman.CurlIdentity

/-! # The feature isometry em : V_κ → L²(Ω) × L²(Ω)², em v = (curl v, √κ v)

`notes/lean/curl-identity-spec.md`, concrete-layer item 5. `Feature` is the L² product of the scalar
`CurlL2 = L²(Ω; ℂ)` and `Mass = L²(Ω; ℂ²)`, with ⟪(a, b), (a', b')⟫ = ⟪a, a'⟫ + ⟪b, b'⟫. The curl map is
`curlL ∘ γ` (γ the gradient map of `TransportMap`, `curlL g = g₀₁ − g₁₀`), so no new extension to the
completion is needed. On trial fields ⟪curl v, curl u⟫ = ⟪γ v, γ u⟫ is the curl identity
(`VK.curl_identity`); by density it holds on V_κ, and then

  ⟪em x, em y⟫ = ⟪γ x, γ y⟫ + κ ⟪ι x, ι y⟫ = ⟪x, (𝒦 + κ𝒩) y⟫ = ⟪x, y⟫     (`gradOp_add_massOp`),

so `em` is a linear isometry (`LinearMap.isometryOfInner`). It is the paper's flat feature map
(paper.tex:2796–2812) read in Cartesian measure; the polar change of variables (`StreamNorm.lean`) identifies
the two on the trial fields.

Control: `em` is nonzero on the curl of the bump (`em_curlElem_ne_zero`).
-/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory UniformSpace
open scoped ComplexConjugate

/-- Scalar L²(Ω). -/
abbrev CurlL2 : Type := Lp ℂ 2 dx

/-- The feature space L²(Ω) × L²(Ω)² with the L² product norm. -/
abbrev Feature : Type := WithLp 2 (CurlL2 × Mass)

/-- `g ↦ g₀₁ − g₁₀`: the curl read off a gradient matrix `(∂ᵢu_k)_{(i,k)}`. -/
def curlL : EuclideanSpace ℂ (Idx × Idx) →L[ℂ] ℂ :=
  EuclideanSpace.proj (𝕜 := ℂ) ((0 : Idx), (1 : Idx)) - EuclideanSpace.proj (𝕜 := ℂ) ((1 : Idx), (0 : Idx))

lemma curlL_gvec (f : Field ℂ) (x : Point) : curlL (gvec f x) = curlAt f x := by
  simp [curlL, curlAt]

variable (κ : ℝ) [Fact (0 < κ)]

/-- The curl map V_κ → L²(Ω). -/
def curlMap : Vκ κ →L[ℂ] CurlL2 := (curlL.compLpL 2 dx) ∘L γ κ

theorem inner_curlMap_toVκ (u v : TestSol κ) :
    inner ℂ (curlMap κ (toVκ κ v)) (curlMap κ (toVκ κ u)) =
      ∫ x, conj (curlAt v.val x) * curlAt u.val x ∂dx := by
  simp only [curlMap, ContinuousLinearMap.comp_apply, γ_toVκ, γ₀_apply]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [curlL.coeFn_compLpL (γ₀ₗ κ v), curlL.coeFn_compLpL (γ₀ₗ κ u),
    coeFn_γ₀ₗ κ v, coeFn_γ₀ₗ κ u] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, curlL_gvec, curlL_gvec, RCLike.inner_apply']

/-- The curl identity on V_κ: ⟪curl x, curl y⟫ = ⟪γ x, γ y⟫. -/
theorem inner_curlMap (x y : Vκ κ) :
    inner ℂ (curlMap κ x) (curlMap κ y) = inner ℂ (γ κ x) (γ κ y) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    induction y using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      change inner ℂ (curlMap κ (toVκ κ v)) (curlMap κ (toVκ κ u)) =
        inner ℂ (γ κ (toVκ κ v)) (γ κ (toVκ κ u))
      rw [inner_curlMap_toVκ, γ_toVκ, γ_toVκ, γ₀_apply, γ₀_apply, inner_γ₀ₗ,
        curl_identity u.lip v.lip]

/-- em as a linear map. -/
def emₗ : Vκ κ →ₗ[ℂ] Feature where
  toFun x := WithLp.toLp 2 (curlMap κ x, ((Real.sqrt κ : ℝ) : ℂ) • ι κ x)
  map_add' x y := by
    rw [← WithLp.toLp_add]
    congr 1
    simp [smul_add]
  map_smul' c x := by
    rw [← WithLp.toLp_smul]
    congr 1
    simp only [map_smul, RingHom.id_apply, Prod.smul_mk]
    rw [smul_comm]

theorem inner_emₗ (x y : Vκ κ) : inner ℂ (emₗ κ x) (emₗ κ y) = inner ℂ x y := by
  simp only [emₗ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [inner_curlMap, ← inner_gradOp, ← inner_massOp, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (le_of_lt Fact.out), ← inner_smul_right, ← ContinuousLinearMap.smul_apply,
    ← inner_add_right, ← ContinuousLinearMap.add_apply, gradOp_add_massOp]
  rfl

/-- **The feature isometry** em v = (curl v, √κ v). -/
def em : Vκ κ →ₗᵢ[ℂ] Feature := (emₗ κ).isometryOfInner (inner_emₗ κ)

theorem em_apply (x : Vκ κ) :
    em κ x = WithLp.toLp 2 (curlMap κ x, ((Real.sqrt κ : ℝ) : ℂ) • ι κ x) := rfl

/-- Control: em is not the zero map. -/
theorem em_curlElem_ne_zero : em κ (toVκ κ (curlElem κ)) ≠ 0 := by
  intro h
  have := (em κ).norm_map (toVκ κ (curlElem κ))
  rw [h, norm_zero] at this
  exact curlElem_ne_zero κ (norm_eq_zero.1 this.symm)

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.inner_curlMap
#print axioms Karman.Wake.VK.em
#print axioms Karman.Wake.VK.em_curlElem_ne_zero
