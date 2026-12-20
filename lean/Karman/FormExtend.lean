import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Operators of bounded forms on the completion of a pre-Hilbert space

A bounded sesquilinear form `B` on a pre-Hilbert space `E₀` (conjugate-linear in the first slot) has a unique operator
`formOp B` on the completion with `⟪y, formOp B x⟫ = B y x` on `E₀`. This serves the mass operator, the transport
operators and the frozen pencil on `V_κ` (`../notes/lean/concrete-layer.md`, items 2–3).

Designs compared: (i) rejected, extend `B` by `UniformSpace.Completion.extension₂` as a function and prove
sesquilinearity and boundedness of the extension by hand; (ii) adopted, extend twice with
`ContinuousLinearMap.extend` (first the dual map `f ↦ f.extend`, an isometry, then `B` itself) and take the Riesz operator
`continuousLinearMapOfBilin`, so linearity, continuity and the norm bound come from Mathlib. -/

noncomputable section
namespace Karman.Forms
open UniformSpace

variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]

local notation "Ĕ" => Completion E₀

theorem dense_coe : DenseRange (Completion.toComplL : E₀ →L[ℂ] Ĕ) := by
  simpa [Completion.coe_toComplL] using Completion.denseRange_coe (α := E₀)

theorem inducing_coe : IsUniformInducing (Completion.toComplL : E₀ →L[ℂ] Ĕ) := by
  simpa [Completion.coe_toComplL] using Completion.isUniformInducing_coe E₀

theorem extend_coe (f : E₀ →L[ℂ] ℂ) (x : E₀) :
    ContinuousLinearMap.extend f (Completion.toComplL : E₀ →L[ℂ] Ĕ) (x : Ĕ) = f x :=
  ContinuousLinearMap.extend_eq f dense_coe inducing_coe x

/-- Extension along the embedding, as a linear map of functionals. -/
def extendDualₗ : (E₀ →L[ℂ] ℂ) →ₗ[ℂ] (Ĕ →L[ℂ] ℂ) where
  toFun f := ContinuousLinearMap.extend f (Completion.toComplL : E₀ →L[ℂ] Ĕ)
  map_add' f g := by
    refine ContinuousLinearMap.extend_unique _ dense_coe inducing_coe _ ?_
    ext x
    simp [extend_coe]
  map_smul' c f := by
    refine ContinuousLinearMap.extend_unique _ dense_coe inducing_coe _ ?_
    ext x
    simp [extend_coe]

theorem norm_extendDualₗ_le (f : E₀ →L[ℂ] ℂ) : ‖extendDualₗ f‖ ≤ 1 * ‖f‖ := by
  show ‖ContinuousLinearMap.extend f (Completion.toComplL : E₀ →L[ℂ] Ĕ)‖ ≤ 1 * ‖f‖
  have := ContinuousLinearMap.opNorm_extend_le (N := 1) f dense_coe
    (fun x => by simp [Completion.norm_coe])
  simpa using this

/-- Extension of a continuous functional on `E₀` to the completion, as a continuous linear map. -/
def extendDual : (E₀ →L[ℂ] ℂ) →L[ℂ] (Ĕ →L[ℂ] ℂ) :=
  ⟨extendDualₗ, AddMonoidHomClass.continuous_of_bound (extendDualₗ (E₀ := E₀)) 1 norm_extendDualₗ_le⟩

theorem extendDual_coe (f : E₀ →L[ℂ] ℂ) (x : E₀) : extendDual f (x : Ĕ) = f x := by
  exact extend_coe f x

/-- The form extended to the completion. -/
def formExt (B : E₀ →L⋆[ℂ] E₀ →L[ℂ] ℂ) : Ĕ →L⋆[ℂ] Ĕ →L[ℂ] ℂ :=
  (extendDual.comp B).extend Completion.toComplL

theorem formExt_coe (B : E₀ →L⋆[ℂ] E₀ →L[ℂ] ℂ) (y x : E₀) : formExt B (y : Ĕ) (x : Ĕ) = B y x := by
  have h := ContinuousLinearMap.extend_eq (extendDual.comp B) dense_coe inducing_coe y
  simp only [Completion.coe_toComplL] at h
  rw [formExt, h, ContinuousLinearMap.comp_apply, extendDual_coe]

/-- The operator of the form: `⟪v, formOp B w⟫ = formExt B v w`. -/
def formOp (B : E₀ →L⋆[ℂ] E₀ →L[ℂ] ℂ) : Ĕ →L[ℂ] Ĕ :=
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin (formExt B))

theorem inner_formOp (B : E₀ →L⋆[ℂ] E₀ →L[ℂ] ℂ) (v w : Ĕ) :
    inner ℂ v (formOp B w) = formExt B v w := by
  rw [formOp, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]

theorem inner_formOp_coe (B : E₀ →L⋆[ℂ] E₀ →L[ℂ] ℂ) (y x : E₀) :
    inner ℂ (y : Ĕ) (formOp B x) = B y x := by
  rw [inner_formOp, formExt_coe]

/-- Uniqueness: an operator on the completion is determined by its form on `E₀`. -/
theorem eq_formOp (B : E₀ →L⋆[ℂ] E₀ →L[ℂ] ℂ) (T : Ĕ →L[ℂ] Ĕ)
    (h : ∀ y x : E₀, inner ℂ (y : Ĕ) (T x) = B y x) : T = formOp B := by
  have key : ∀ v w : Ĕ, inner ℂ v (T w) = inner ℂ v (formOp B w) := by
    intro v w
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih y =>
      induction w using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih x => rw [h, inner_formOp_coe]
  ext w
  exact ext_inner_left ℂ fun v => key v w


theorem norm_formExt_le (B : E₀ →L⋆[ℂ] E₀ →L[ℂ] ℂ) {C : ℝ}
    (hb : ∀ y x : E₀, ‖B y x‖ ≤ C * ‖y‖ * ‖x‖) (v w : Ĕ) : ‖formExt B v w‖ ≤ C * ‖v‖ * ‖w‖ := by
  induction v using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih y =>
    induction w using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x => rw [formExt_coe, Completion.norm_coe, Completion.norm_coe]; exact hb y x

/-- The operator of a form bounded by `C` has norm at most `C`. -/
theorem norm_formOp_le (B : E₀ →L⋆[ℂ] E₀ →L[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y x : E₀, ‖B y x‖ ≤ C * ‖y‖ * ‖x‖) (w : Ĕ) : ‖formOp B w‖ ≤ C * ‖w‖ := by
  have h := norm_formExt_le B hb (formOp B w) w
  rw [← inner_formOp, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h
  rcases (norm_nonneg (formOp B w)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have := le_of_mul_le_mul_right (by linarith : ‖formOp B w‖ * ‖formOp B w‖ ≤ C * ‖w‖ * ‖formOp B w‖) h0
    exact this

/-- A bounded sesquilinear form (conjugate-linear in the first slot) as a continuous form. -/
def mkForm (b : E₀ → E₀ → ℂ)
    (h₁ : ∀ y y' x, b (y + y') x = b y x + b y' x) (h₂ : ∀ (c : ℂ) y x, b (c • y) x = star c * b y x)
    (h₃ : ∀ y x x', b y (x + x') = b y x + b y x') (h₄ : ∀ (c : ℂ) y x, b y (c • x) = c * b y x)
    (C : ℝ) (hb : ∀ y x, ‖b y x‖ ≤ C * ‖y‖ * ‖x‖) : E₀ →L⋆[ℂ] E₀ →L[ℂ] ℂ :=
  (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) b h₁ h₂ h₃ h₄).mkContinuous₂ C hb

theorem mkForm_apply (b : E₀ → E₀ → ℂ) h₁ h₂ h₃ h₄ (C : ℝ) hb (y x : E₀) :
    mkForm b h₁ h₂ h₃ h₄ C hb y x = b y x := rfl

#print axioms inner_formOp_coe
#print axioms norm_formOp_le
#print axioms mkForm_apply
#print axioms eq_formOp

end Karman.Forms
