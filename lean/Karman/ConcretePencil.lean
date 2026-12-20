import Karman.TransportMap
import Karman.StreamPencil
import Karman.JetPoly
import Karman.Localization

/-! # The pencil of `paper.tex` (pencil) on E = V_κ, κ = `rotKappa 1`

Paper 1413–1426: with 𝒦, 𝓜 the gradient and mass forms of V_κ and 𝒯(b) the transport form,

  𝓛 = (λ_c/λ) 𝒦 + μ̂ 𝓜 + λ_c 𝒯(e₁ + C(λ) + g),   μ̂ = ν₀ + ν₁ h_λ + t_* t,   h_λ = λ − λ_c,

with the binary64 constants `LC`, `NU`, `SLOPE`, `T0` (`Localization.lean`). Split as a pencil in t:
`L = (LC/λ)𝒦 + (NU + SLOPE (λ − LC))𝒩 + LC·W` and `M = T0·𝒩`, which is the form `blocks` requires.

The transport block enters as a parameter `W` (an operator for each real λ; for the frozen pencil, an
operator for each centre `l` and complex `z`). It is `𝒯(e₁ + C(λ) + g)` once the steady groups supply the
base velocity; the transport operator of a real bounded field is `transOp` (`TransportMap.lean`). Everything
here holds for any `W`, so the shape clauses of `bandData`, `blocks` and `variation` become definitional and
no longer depend on what `W` is.

The trial polynomials: `U t = Σ_{j<6} s^a t^b V₀ⱼ` and `Z t = Σ_{j<6} s̄^a t^b V₁ⱼ` (`monoC`), with
`s = (z − LC)/H0`; `u`, `z` are the unit vectors along `U 0`, `Z 0`.

Designs compared for the operators (one line each):
(i) rejected: Riesz operators of each integral form through `FormExtend.formOp` (one Cauchy–Schwarz argument
per form);
(ii) adopted: 𝒩 = ι*ι and 𝒦 = γ*γ from the L² maps of `MassMap`/`TransportMap`, so that the defining
identities are `adjoint_inner_right` and 𝒦 + κ𝒩 = I is proved once (`gradOp_add_massOp`).
-/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory
open scoped ComplexConjugate
open JetData (monoC)

/-- E = V_κ at the archives' κ = `rotKappa 1`. -/
abbrev E₁ : Type := Vκ (rotKappa 1)

/-! ## The gradient form on trial fields, and a control for γ -/

/-- On trial fields the gradient operator is the paper's form `∫ Σ conj(∂ᵢ vₖ) ∂ᵢ uₖ`. -/
theorem inner_gradOp_toVκ (κ : ℝ) [Fact (0 < κ)] (u v : TestSol κ) :
    inner ℂ (toVκ κ v) (gradOp κ (toVκ κ u)) =
      ∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i v.val x k) * partialD i u.val x k ∂dx := by
  rw [inner_gradOp, γ_toVκ, γ_toVκ, γ₀_apply, γ₀_apply]
  exact inner_γ₀ₗ κ u v

/-! ## Unit vectors -/

/-- The unit vector along `x` (zero if `x = 0`). -/
def unitOf (x : E₁) : E₁ := ((‖x‖⁻¹ : ℝ) : ℂ) • x

theorem norm_unitOf {x : E₁} (hx : x ≠ 0) : ‖unitOf x‖ = 1 := by
  rw [unitOf, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)

theorem eq_smul_unitOf (x : E₁) : x = ((‖x‖ : ℝ) : ℂ) • unitOf x := by
  by_cases hx : x = 0
  · simp [hx, unitOf]
  · rw [unitOf, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),
      Complex.ofReal_one, one_smul]

/-! ## The pencil -/

/-- `L` at complex λ = z with transport block `W`. -/
def pencilL (z : ℂ) (W : E₁ →L[ℂ] E₁) : E₁ →L[ℂ] E₁ :=
  ((LC : ℂ) / z) • gradOp (rotKappa 1) + (NU + SLOPE * (z - LC)) • massOp (rotKappa 1) +
    (LC : ℂ) • W

/-- `M = T0 · 𝒩`. -/
def pencilM : E₁ →L[ℂ] E₁ := (T0 : ℂ) • massOp (rotKappa 1)

/-- Direct trial polynomial `U t = Σ_{j<6} monoC s t j • V 0 j`. -/
def trialU (V : ℕ → ℕ → E₁) (s t : ℂ) : E₁ := ∑ j ∈ Finset.range 6, monoC s t j • V 0 j

/-- Adjoint trial polynomial `Z t = Σ_{j<6} monoC s̄ t j • V 1 j`. -/
def trialZ (V : ℕ → ℕ → E₁) (s t : ℂ) : E₁ := ∑ j ∈ Finset.range 6, monoC (star s) t j • V 1 j

/-- The pencil at complex λ = z, with `s = (z − LC)/H0`. -/
def pencilAt (V : ℕ → ℕ → E₁) (z : ℂ) (W : E₁ →L[ℂ] E₁) : StreamPencil E₁ where
  L := pencilL z W
  M := pencilM
  U := trialU V ((z - LC) / H0)
  Z := trialZ V ((z - LC) / H0)
  u := unitOf (trialU V ((z - LC) / H0) 0)
  z := unitOf (trialZ V ((z - LC) / H0) 0)

/-- The real pencil `realP` (paper (pencil) at real λ). -/
def realPencil (V : ℕ → ℕ → E₁) (W : ℝ → E₁ →L[ℂ] E₁) (l : ℝ) : StreamPencil E₁ :=
  pencilAt V (l : ℂ) (W l)

/-- The frozen pencil `frozenP l z`: base field held at the real centre `l`, λ = z complex. -/
def frozenPencil (V : ℕ → ℕ → E₁) (Wf : ℝ → ℂ → E₁ →L[ℂ] E₁) (l : ℝ) (z : ℂ) :
    StreamPencil E₁ :=
  pencilAt V z (Wf l z)

/-! ## The shape clauses, by definition -/

/-- The first two conjuncts of `blocks`, with K = 𝒦, N = 𝒩. -/
theorem realPencil_blocks_shape (V : ℕ → ℕ → E₁) (W : ℝ → E₁ →L[ℂ] E₁) (l : ℝ) :
    (realPencil V W l).L = ((LC : ℂ) / l) • gradOp (rotKappa 1) +
        (NU + SLOPE * ((l : ℂ) - LC)) • massOp (rotKappa 1) + (LC : ℂ) • W l ∧
      (realPencil V W l).M = (T0 : ℂ) • massOp (rotKappa 1) :=
  ⟨rfl, rfl⟩

theorem scaled_cast (l : ℝ) : ((scaled l : ℝ) : ℂ) = ((l : ℂ) - LC) / H0 := by
  simp [scaled]

/-- The trial clauses of `band A s` for `A = pencilAt V z W`, `s = (z − LC)/H0`. The unit-vector clauses
need `U 0 ≠ 0`, `Z 0 ≠ 0` (a property of the stored trials). -/
theorem pencilAt_band_shape (V : ℕ → ℕ → E₁) (z : ℂ) (W : E₁ →L[ℂ] E₁) :
    let A := pencilAt V z W
    let s := (z - LC) / H0
    (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC s t j • V 0 j) ∧
    (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star s) t j • V 1 j) ∧
    (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
    (A.U 0 ≠ 0 → ‖A.u‖ = 1) ∧ (A.Z 0 ≠ 0 → ‖A.z‖ = 1) :=
  ⟨fun _ => rfl, fun _ => rfl, ⟨_, _, eq_smul_unitOf _, eq_smul_unitOf _⟩,
    fun h => norm_unitOf h, fun h => norm_unitOf h⟩

/-- `bandData`'s mass clause for every pencil built here. -/
theorem pencilAt_mass (V : ℕ → ℕ → E₁) (z : ℂ) (W : E₁ →L[ℂ] E₁) :
    ∃ ι' : E₁ →ₗ[ℂ] Mass, (∀ x, ‖ι' x‖ ≤ ‖x‖ / massScale) ∧
      (∀ x y, inner ℂ y ((pencilAt V z W).M x) = (T0 : ℂ) * inner ℂ (ι' y) (ι' x)) :=
  mass_clause_pencil _ rfl

/-! ## The shape clauses of `variation` -/

theorem frozen_at_centre (V : ℕ → ℕ → E₁) (W : ℝ → E₁ →L[ℂ] E₁) (Wf : ℝ → ℂ → E₁ →L[ℂ] E₁)
    (l : ℝ) (h : Wf l l = W l) : frozenPencil V Wf l l = realPencil V W l := by
  simp only [frozenPencil, realPencil, h]

theorem realPencil_M (V : ℕ → ℕ → E₁) (W : ℝ → E₁ →L[ℂ] E₁) (l s : ℝ) :
    (realPencil V W s).M = (realPencil V W l).M := rfl

theorem frozenPencil_M (V : ℕ → ℕ → E₁) (W : ℝ → E₁ →L[ℂ] E₁) (Wf : ℝ → ℂ → E₁ →L[ℂ] E₁)
    (l : ℝ) (s : ℂ) : (frozenPencil V Wf l s).M = (realPencil V W l).M := rfl

/-- Holomorphy of the frozen `L` in z away from 0, given holomorphy of the transport block. -/
theorem frozenPencil_L_contDiffAt (V : ℕ → ℕ → E₁) (Wf : ℝ → ℂ → E₁ →L[ℂ] E₁) (l : ℝ) {z : ℂ}
    (hz : z ≠ 0) (hW : ContDiffAt ℂ 1 (Wf l) z) :
    ContDiffAt ℂ 1 (fun s => (frozenPencil V Wf l s).L) z := by
  have h1 : ContDiffAt ℂ 1 (fun s : ℂ => (LC : ℂ) / s) z :=
    contDiffAt_const.div contDiffAt_id hz
  have h2 : ContDiffAt ℂ 1 (fun s : ℂ => NU + SLOPE * (s - LC)) z := by fun_prop
  exact ((h1.smul contDiffAt_const).add (h2.smul contDiffAt_const)).add
    (hW.const_smul (LC : ℂ))

/-- Smoothness of the real `L` in λ away from 0, given smoothness of the transport block. -/
theorem realPencil_L_contDiffAt (V : ℕ → ℕ → E₁) (W : ℝ → E₁ →L[ℂ] E₁) {l : ℝ} (hl : l ≠ 0)
    (hW : ContDiffAt ℝ 1 W l) : ContDiffAt ℝ 1 (fun s => (realPencil V W s).L) l := by
  have hc : ContDiffAt ℝ 1 (fun s : ℝ => (s : ℂ)) l := Complex.ofRealCLM.contDiff.contDiffAt
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
  have h1c : ContDiffAt ℂ 1 (fun w : ℂ => (LC : ℂ) / w) (l : ℂ) :=
    contDiffAt_const.div contDiffAt_id hl'
  have h1 : ContDiffAt ℝ 1 (fun s : ℝ => (LC : ℂ) / (s : ℂ)) l :=
    (h1c.restrict_scalars ℝ).comp l hc
  have h2 : ContDiffAt ℝ 1 (fun s : ℝ => NU + SLOPE * ((s : ℂ) - LC)) l :=
    contDiffAt_const.add (contDiffAt_const.mul (hc.sub contDiffAt_const))
  exact ((h1.smul contDiffAt_const).add (h2.smul contDiffAt_const)).add
    (hW.const_smul (LC : ℂ))

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.inner_gradOp_toVκ
#print axioms Karman.Wake.VK.realPencil_blocks_shape
#print axioms Karman.Wake.VK.pencilAt_band_shape
#print axioms Karman.Wake.VK.pencilAt_mass
#print axioms Karman.Wake.VK.frozen_at_centre
#print axioms Karman.Wake.VK.frozenPencil_L_contDiffAt
#print axioms Karman.Wake.VK.realPencil_L_contDiffAt
