import Karman.StreamNorm
import Karman.FeatureMap
import Karman.AuxFields
import Karman.BaseBound
import Karman.TrialFields

/-! # The stress columns `rT A k i` as elements of `Feature`

`notes/lean/stress-columns-spec.md` (with its 02:15 addendum), items 1–2. Program:
`../karman/rigour/certificates/oscillation/tools/jetcheck.py` (fb00dd7), `Eval.cols` lines 64–145; the
base fields `f[0..11]` are `meshcert.fields(c, mode=True)` (lines 11–19): `[M, E]` followed by
`(px·M2, pt·M2, lp·M2, px·M, pt·M)` for the λ-orders `j = 0, 1` of `polyres.Cell(S, e, .04)`, whose order-`j`
coefficient carries the factor `.04^j` (`hp = hpar ** arange(nk)`).

## 1. `flatFeature`

A *flat triple* `F : Fin 3 → ℝ → ℝ → ℂ` is three functions of `(ξ, θ)` on the half strip `θ ∈ [0, π]`.
For `x ∈ Ω` put `z = toC x`, `w = log z = ξ + iθ` (principal, `θ ∈ (−π, π]`), `σ = −1` if `θ < 0` else `1`,
`c = 2^{-1/2}`. Then

  curl slot: `−c |z|⁻¹ F₀(ξ, |θ|)`,
  velocity slots: `c (−(z⁻¹)_im F₁ + (z⁻¹)_re σF₂,  −((z⁻¹)_re F₁ + (z⁻¹)_im σF₂))` at `(ξ, |θ|)`,

(`z⁻¹ = e^{−ξ}(cos θ − i sin θ)`): `F₀, F₁` are extended evenly and `F₂` oddly across the axis, and the
polar Jacobian `|z|²` with the `½` of the full plane turns `∫_Ω` into `∫_{(0,∞)×(0,π)} dξ dθ`.
`flatFeature F` is the element of `Feature = L²(Ω) × L²(Ω)²` with these two functions as representatives
when both are in L², and `0` otherwise (total definition; the L² condition is part of what a use proves).

`em_streamField`: for a `StreamHyp` stream `Ψ` even under `w ↦ w̄` (all trial streams are),
`em (streamField Ψ) = flatFeature (e^{−ξ}ΔΨ, √κ Ψ_ξ, √κ Ψ_θ)` — the program's `V` features
`(f₀·lap, k·dx, k·dt)` with the true `e^{−ξ}` in place of its surrogate `f₀`. (`trialV_em`: the archive's
trials.)

## 2. `rT A k i` — term-by-term table

Side `k = 0` direct (`X`, archive `A.coeff 0`), `k = 1` adjoint (`Y`, `A.coeff 1`; `ν, ν₁` conjugated).
Trial order `n < 6` has bidegree `degree n`; stress monomial `i < 13` has bidegree `degree i`
(`JetData.degree` = `stresses` of jetcheck.py:8–10). Per trial `n`: `ψ = trialPsi (A.coeff k n)`,
`H = auxH`, `Q = auxQ` of the same coefficient vector (`AuxFields`, entries from 944917 on).
`κ = rotKappa 1`, `√κ = self.k`, `λ_c = LC = self.lam`, `c = LC/√κ`, `η = −H0/LC` (`H0` = `closing.H`),
`T0` = `closing.T`.

| program (jetcheck.py)              | Lean (`progField m`, `trialLap/Dx/Dt`, `auxDξ/auxDθ`)                       |
|------------------------------------|----------------------------------------------------------------------------|
| `f[0]` (surrogate of `M = e^{−ξ}`)  | `exp (−ξ)` exactly                                                          |
| `f[1]` (surrogate of `E = e^{ξ}`)   | `exp ξ` exactly                                                             |
| `f[2..6]` = `px·M2, pt·M2, lp·M2, px·M, pt·M` at λ_c | `e^{−2ξ}Ψ_ξ, e^{−2ξ}Ψ_θ, e^{−2ξ}ΔΨ, e^{−ξ}Ψ_ξ, e^{−ξ}Ψ_θ` of `baseFlat LC` |
| `f[7..11]` (order-1 coefficient, factor `.04`) | `H0 · ∂_λ` at `LC` of the same five fields                         |
| `px, pt, lp` of the base            | derivatives (`deriv`) of `baseFlat l ξ θ = baseStream l (e^ξ cos θ, e^ξ sin θ)` |
| `lap, dx, dt` (local Hermite stream) | `lapLP ψ, dξ ψ, dθ ψ` at `ξ + iθ` (`StreamNorm`)                           |
| `h(1,0), h(0,1), g(1,0), g(0,1)`     | `∂_ξ H, ∂_θ H, ∂_ξ Q, ∂_θ Q` (`deriv` along the coordinate lines)         |
| `A[0] = (1,0,lap)+(1,1,h)`          | `e^{−ξ} lap + e^{ξ} H`                                                      |
| `A[1] = h(1,0)/k − g(0,1)/k + ν dx/k` | `(H_ξ − Q_θ + ν ψ_ξ)/√κ`                                                 |
| `A[2] = h(0,1)/k + g(1,0)/k + ν dt/k` | `(H_θ + Q_ξ + ν ψ_θ)/√κ`                                                 |
| `D[0] = η f₀ lap`, `D[1,2] = H·slope/k (dx, dt)` | `η e^{−ξ} lap`, `H0·ν₁/√κ (ψ_ξ, ψ_θ)`                          |
| convection, direct, `l ∈ {0, 5}`: `P[1] += c f[l+3] lap + c f[l+4] dt`, `P[2] += −c f[l+2] lap − c f[l+4] dx` | `convTerm false` |
| convection, adjoint: `P[0] += λ_c(f[l+6] dx − f[l+5] dt)`, `P[1] += −c f[l+4] dt`, `P[2] += c f[l+4] dx` | `convTerm true` |
| `add(0,0,A)`, `add(1,0,D)`, `add(0,1,B,T)` (k = 1, 2), `add(2,0,V[0],η²)` (k = 0) | shifts `shiftDeg` = (0,0), (1,0), (0,1), (2,0) in `stressTerm` |
| `B[1,2] = (dx, dt)/k`               | `(ψ_ξ, ψ_θ)/√κ`, times `T0`                                                 |
| `R[ii,k] += v`, `ii = index(degree n + shift)` | `stressFlat`: sum over `n < 6`, shifts with `degree n + shift = degree i` |

The quadrature weights `self.W` are the flat measure `dξ dθ` on `(0, ξL) × (0, π)`; `rT A k i := flatFeature
(stressFlat A k i)`. Every field is the TRUE one: no surrogate enters.

Controls: `ctrl_shift_table` (the (2,0) term of trial order (1,0) is monomial 6, not 3);
`ctrl_em_ne_flat_zero` (must fail: the control stream's `em` is not `flatFeature` of the zero triple).
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter
open scoped ComplexConjugate Real

/-! ## 1. The flat feature map -/

/-- Three functions of `(ξ, θ)` on the half strip. -/
abbrev Flat : Type := Fin 3 → ℝ → ℝ → ℂ

/-- `−1` below the axis (`Im w < 0`), `1` otherwise. -/
def sgnIm (w : ℂ) : ℂ := if w.im < 0 then -1 else 1

/-- The reflected point `Re w + i |Im w|`. -/
def halfPt (w : ℂ) : ℂ := (w.re : ℂ) + ((|w.im| : ℝ) : ℂ) * Complex.I

/-- Evaluation of a half-strip function at the reflected point. -/
def atHalf (f : ℝ → ℝ → ℂ) (w : ℂ) : ℂ := f w.re |w.im|

/-- The principal log-polar point of `x`. -/
def lp (x : Point) : ℂ := Complex.log (toC x)

/-- `c = 2^{-1/2}`, the half-plane convention of `streamField`. -/
def c2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- Curl slot of `flatFeature`. -/
def curlFn (F : Flat) (x : Point) : ℂ :=
  -c2 * ((‖toC x‖⁻¹ : ℝ) : ℂ) * atHalf (F 0) (lp x)

/-- Velocity slots of `flatFeature`. -/
def velFn (F : Flat) (x : Point) : EuclideanSpace ℂ Idx :=
  WithLp.toLp 2 ![
    c2 * (-(((toC x)⁻¹.im : ℝ) : ℂ) * atHalf (F 1) (lp x) +
      (((toC x)⁻¹.re : ℝ) : ℂ) * (sgnIm (lp x) * atHalf (F 2) (lp x))),
    -c2 * ((((toC x)⁻¹.re : ℝ) : ℂ) * atHalf (F 1) (lp x) +
      (((toC x)⁻¹.im : ℝ) : ℂ) * (sgnIm (lp x) * atHalf (F 2) (lp x)))]

/-- **The flat feature map**: the element of `Feature` with representatives `curlFn F`, `velFn F` when both
are square integrable on Ω, `0` otherwise. -/
def flatFeature (F : Flat) : VK.Feature :=
  haveI := Classical.propDecidable
  if h : MemLp (curlFn F) 2 dx ∧ MemLp (velFn F) 2 dx then
    WithLp.toLp 2 (h.1.toLp _, h.2.toLp _)
  else 0

/-- The flat features of a stream: `(e^{−ξ}ΔΨ, √κ Ψ_ξ, √κ Ψ_θ)` at `ξ + iθ`. -/
def streamFlat (κ : ℝ) (Ψ : ℂ → ℂ) : Flat := ![
  fun ξ θ => ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ ((ξ : ℂ) + (θ : ℂ) * Complex.I),
  fun ξ θ => ((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ ((ξ : ℂ) + (θ : ℂ) * Complex.I),
  fun ξ θ => ((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ ((ξ : ℂ) + (θ : ℂ) * Complex.I)]

lemma halfPt_of_nonneg {w : ℂ} (h : ¬ w.im < 0) : halfPt w = w := by
  apply Complex.ext <;> simp [halfPt, abs_of_nonneg (not_lt.1 h)]

lemma halfPt_of_neg {w : ℂ} (h : w.im < 0) : halfPt w = conj w := by
  apply Complex.ext <;> simp [halfPt, abs_of_neg h]

section Even
variable {Ψ : ℂ → ℂ} (he : ∀ w, Ψ (conj w) = Ψ w)
include he

lemma lapLP_halfPt (w : ℂ) : lapLP Ψ (halfPt w) = lapLP Ψ w := by
  by_cases h : w.im < 0
  · rw [halfPt_of_neg h, lapLP_conj he]
  · rw [halfPt_of_nonneg h]

lemma dξ_halfPt (w : ℂ) : dξ Ψ (halfPt w) = dξ Ψ w := by
  by_cases h : w.im < 0
  · rw [halfPt_of_neg h, dξ_conj he]
  · rw [halfPt_of_nonneg h]

lemma dθ_halfPt (w : ℂ) : sgnIm w * dθ Ψ (halfPt w) = dθ Ψ w := by
  by_cases h : w.im < 0
  · rw [halfPt_of_neg h, dθ_conj he, sgnIm, if_pos h]; ring
  · rw [halfPt_of_nonneg h, sgnIm, if_neg h, one_mul]

end Even

lemma norm_inv_exp_re {x : Point} (hx : x ∈ Ω) :
    ‖toC x‖⁻¹ * Real.exp (-(lp x).re) = (Complex.normSq (toC x))⁻¹ := by
  have hz := StreamHyp.toC_ne_zero_of_mem hx
  have hn : 0 < ‖toC x‖ := norm_pos_iff.2 hz
  rw [lp, Complex.log_re, Real.exp_neg, Real.exp_log hn, Complex.normSq_eq_norm_sq]
  ring

/-- Pointwise curl slot for an even stream. -/
lemma curl_pt {Ψ : ℂ → ℂ} (he : ∀ w, Ψ (conj w) = Ψ w) (κ : ℝ) {x : Point} (hx : x ∈ Ω) :
    -c2 * ((Complex.normSq (toC x) : ℂ)⁻¹ * lapLP Ψ (lp x)) = curlFn (streamFlat κ Ψ) x := by
  have h1 := norm_inv_exp_re hx
  have h2 : ((‖toC x‖⁻¹ : ℝ) : ℂ) * ((Real.exp (-(lp x).re) : ℝ) : ℂ) =
      (Complex.normSq (toC x) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, h1, Complex.ofReal_inv]
  have h3 : lapLP Ψ (halfPt (lp x)) = lapLP Ψ (lp x) := lapLP_halfPt he _
  simp only [curlFn, atHalf, streamFlat, Matrix.cons_val_zero]
  rw [show ((lp x).re : ℂ) + ((|(lp x).im| : ℝ) : ℂ) * Complex.I = halfPt (lp x) from rfl, h3, ← h2]
  ring

/-- Pointwise velocity slots for an even stream. -/
lemma vel_pt {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) (he : ∀ w, Ψ (conj w) = Ψ w)
    (κ : ℝ) {x : Point} (hx : x ∈ Ω) :
    ((Real.sqrt κ : ℝ) : ℂ) • VK.vec (curlOf c2 (liftStream Ψ c₀)) x = velFn (streamFlat κ Ψ) x := by
  have hz := StreamHyp.toC_ne_zero_of_mem hx
  obtain ⟨e0, e1⟩ := h.curlOf_liftStream_apply c2 hz (Complex.exp_log hz)
  have hd : dξ Ψ (halfPt (lp x)) = dξ Ψ (lp x) := dξ_halfPt he _
  have ht : sgnIm (lp x) * dθ Ψ (halfPt (lp x)) = dθ Ψ (lp x) := dθ_halfPt he _
  have hp : ((lp x).re : ℂ) + ((|(lp x).im| : ℝ) : ℂ) * Complex.I = halfPt (lp x) := rfl
  ext k
  fin_cases k
  · simp only [velFn, atHalf, streamFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, VK.vec_apply,
      PiLp.toLp_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
    rw [hp, e0, ← lp, ← hd, ← ht]
    ring
  · simp only [velFn, atHalf, streamFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, VK.vec_apply,
      PiLp.toLp_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
    rw [hp, e1, ← lp, ← hd, ← ht]
    ring

/-- **`em` of a trial stream field is `flatFeature` of its flat features** (even streams). -/
theorem em_streamField {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
    (he : ∀ w, Ψ (conj w) = Ψ w) (κ : ℝ) [Fact (0 < κ)] :
    VK.em κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ)) = flatFeature (streamFlat κ Ψ) := by
  set v := streamField Ψ c₀ ξL h κ
  have hc : VK.curlMap κ (VK.toVκ κ v) = VK.curlL.compLpL 2 dx (VK.γ₀ₗ κ v) := by
    simp only [VK.curlMap, ContinuousLinearMap.comp_apply, VK.γ_toVκ, VK.γ₀_apply]
  have h1 : (VK.curlMap κ (VK.toVκ κ v) : Point → ℂ) =ᵐ[dx] curlFn (streamFlat κ Ψ) := by
    rw [hc]
    filter_upwards [VK.curlL.coeFn_compLpL (VK.γ₀ₗ κ v), VK.coeFn_γ₀ₗ κ v,
      StreamHyp.ae_curlAt_liftStream h c2, ae_restrict_mem VK.isOpen_Ω.measurableSet]
      with x hx1 hx2 hx3 hx
    rw [hx1, hx2, VK.curlL_gvec, streamField_val]
    rw [show ((Real.sqrt 2 : ℂ))⁻¹ = c2 from rfl, hx3]
    exact curl_pt he κ hx
  have h2 : ((((Real.sqrt κ : ℝ) : ℂ) • VK.ι κ (VK.toVκ κ v) : VK.Mass) :
      Point → EuclideanSpace ℂ Idx) =ᵐ[dx] velFn (streamFlat κ Ψ) := by
    rw [VK.ι_toVκ, VK.ι₀_apply]
    filter_upwards [Lp.coeFn_smul (((Real.sqrt κ : ℝ) : ℂ)) (VK.ι₀ₗ κ v), VK.coeFn_ι₀ₗ κ v,
      ae_restrict_mem VK.isOpen_Ω.measurableSet] with x hx1 hx2 hx
    rw [hx1, Pi.smul_apply, hx2, streamField_val]
    exact vel_pt h he κ hx
  have m1 : MemLp (curlFn (streamFlat κ Ψ)) 2 dx := (Lp.memLp _).ae_eq h1
  have m2 : MemLp (velFn (streamFlat κ Ψ)) 2 dx := (Lp.memLp _).ae_eq h2
  rw [flatFeature, dif_pos ⟨m1, m2⟩, VK.em_apply]
  congr 1
  exact Prod.ext (Lp.ext (h1.trans (MemLp.coeFn_toLp m1).symm))
    (Lp.ext (h2.trans (MemLp.coeFn_toLp m2).symm))

/-- The archive's trial streams are even under `w ↦ w̄`. -/
lemma trialPsi_even (x : ℕ → ℂ) (w : ℂ) : trialPsi x (conj w) = trialPsi x w := by
  simp [trialPsi, TrialAngular.rho_neg]

/-- `em` of the archive's trial `V k j` is `flatFeature` of its flat features (the program's `V`). -/
theorem trialV_em (A : TrialData.TrialArchive) {k j : ℕ} (hk : k < 2) (hj : j < 6) :
    VK.em (rotKappa 1) (trialV A k j) =
      flatFeature (streamFlat (rotKappa 1) (trialPsi (A.coeff ⟨k, hk⟩ ⟨j, hj⟩))) := by
  rw [trialV_eq A hk hj]
  exact em_streamField _ (trialPsi_even _) _



/-! ## The inner product of two flat features -/

/-- `Σ_s conj F_s G_s` at the reflected point of `w`. -/
def flatDensity (F G : Flat) (w : ℂ) : ℂ :=
  conj (atHalf (F 0) w) * atHalf (G 0) w + conj (atHalf (F 1) w) * atHalf (G 1) w +
    conj (atHalf (F 2) w) * atHalf (G 2) w

lemma pair_alg (c σ R A B N X Y P1 P2 Q1 Q2 : ℂ) (hc : conj c * c = 1 / 2) (hσ : conj σ * σ = 1)
    (hR : conj R = R) (hA : conj A = A) (hB : conj B = B) (hRR : R * R = N) (hAB : A * A + B * B = N) :
    conj (-c * R * X) * (-c * R * Y) +
      (conj (c * (-B * P1 + A * (σ * P2))) * (c * (-B * Q1 + A * (σ * Q2))) +
        conj (-c * (A * P1 + B * (σ * P2))) * (-c * (A * Q1 + B * (σ * Q2)))) =
      (1 / 2 : ℂ) * (N * (conj X * Y + conj P1 * Q1 + conj P2 * Q2)) := by
  simp only [map_mul, map_add, map_neg, hR, hA, hB]
  linear_combination (R * R * (conj X * Y) + (A * A + B * B) * (conj P1 * Q1) +
      (A * A + B * B) * (conj σ * σ) * (conj P2 * Q2)) * hc + (1 / 2 * (conj X * Y)) * hRR +
    (1 / 2 * (conj P1 * Q1 + conj P2 * Q2)) * hAB + (1 / 2 * (A * A + B * B) * (conj P2 * Q2)) * hσ

lemma conj_sgnIm (w : ℂ) : conj (sgnIm w) * sgnIm w = 1 := by
  unfold sgnIm; split_ifs <;> simp

/-- Pointwise: the integrand of `⟪flatFeature F, flatFeature G⟫` is `½ |z|⁻² Σ conj F_s G_s`. -/
lemma pair_pt (F G : Flat) (x : Point) :
    inner ℂ (curlFn F x) (curlFn G x) + inner ℂ (velFn F x) (velFn G x) =
      (1 / 2 : ℂ) * ((Complex.normSq (toC x) : ℂ)⁻¹ * flatDensity F G (lp x)) := by
  have hRR : ((‖toC x‖⁻¹ : ℝ) : ℂ) * ((‖toC x‖⁻¹ : ℝ) : ℂ) = (Complex.normSq (toC x) : ℂ)⁻¹ := by
    rw [Complex.normSq_eq_norm_sq]; push_cast; ring
  have hAB : (((toC x)⁻¹.re : ℝ) : ℂ) * (((toC x)⁻¹.re : ℝ) : ℂ) +
      (((toC x)⁻¹.im : ℝ) : ℂ) * (((toC x)⁻¹.im : ℝ) : ℂ) = (Complex.normSq (toC x) : ℂ)⁻¹ := by
    have hr : (toC x)⁻¹.re * (toC x)⁻¹.re + (toC x)⁻¹.im * (toC x)⁻¹.im =
        (Complex.normSq (toC x))⁻¹ := by
      rw [← Complex.normSq_inv, Complex.normSq_apply]
    exact_mod_cast hr
  simp only [RCLike.inner_apply', PiLp.inner_apply, Fin.sum_univ_two, curlFn, velFn,
    Matrix.cons_val_zero, Matrix.cons_val_one, flatDensity]
  exact pair_alg _ _ _ _ _ _ _ _ _ _ _ _ conj_inv_sqrt_two_mul (conj_sgnIm _) (Complex.conj_ofReal _)
    (Complex.conj_ofReal _) (Complex.conj_ofReal _) hRR hAB

/-- **The inner product of two flat features**, when all four representatives are in L²(Ω):
`⟪flatFeature F, flatFeature G⟫ = ½ ∫_{0<ξ, −π<θ<π} Σ_s conj F_s G_s (ξ, |θ|)`. -/
theorem inner_flatFeature (F G : Flat) (hF : MemLp (curlFn F) 2 dx ∧ MemLp (velFn F) 2 dx)
    (hG : MemLp (curlFn G) 2 dx ∧ MemLp (velFn G) 2 dx) :
    inner ℂ (flatFeature F) (flatFeature G) = (1 / 2 : ℂ) * ∫ w in halfStrip, flatDensity F G w := by
  rw [flatFeature, flatFeature, dif_pos hF, dif_pos hG]
  simp only [WithLp.prod_inner_apply]
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  have hae : ∀ᵐ x ∂dx, inner ℂ (hF.1.toLp _ x) (hG.1.toLp _ x) + inner ℂ (hF.2.toLp _ x) (hG.2.toLp _ x) =
      (1 / 2 : ℂ) * ((Complex.normSq (toC x) : ℂ)⁻¹ * flatDensity F G (lp x)) := by
    filter_upwards [MemLp.coeFn_toLp hF.1, MemLp.coeFn_toLp hG.1, MemLp.coeFn_toLp hF.2,
      MemLp.coeFn_toLp hG.2] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    exact pair_pt F G x
  rw [integral_congr_ae hae, integral_dx_eq_halfStrip, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_halfStrip fun w hw => ?_
  have hn : (Complex.normSq (Complex.exp w) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Complex.normSq_pos.2 (Complex.exp_ne_zero w)).ne'
  simp only [lp, toC.apply_symm_apply, Complex.log_exp hw.2.1 hw.2.2.le, Complex.real_smul]
  field_simp

/-! ## 2. The stress columns -/

/-- The flat point `ξ + iθ`. -/
def pt (ξ θ : ℝ) : ℂ := (ξ : ℂ) + (θ : ℂ) * Complex.I

/-- `∂_ξ G` along the coordinate line (`deriv`; `0` where it does not exist). -/
def auxDξ (G : ℂ → ℂ) (ξ θ : ℝ) : ℂ := deriv (fun s : ℝ => G (pt s θ)) ξ

/-- `∂_θ G` along the coordinate line. -/
def auxDθ (G : ℂ → ℂ) (ξ θ : ℝ) : ℂ := deriv (fun t : ℝ => G (pt ξ t)) θ

/-- The base stream of `BaseFlow` at `λ = l` in flat variables (the uniform stream included). -/
def baseFlat (l ξ θ : ℝ) : ℝ := baseStream l (Real.exp ξ * Real.cos θ, Real.exp ξ * Real.sin θ)

/-- `Ψ_ξ` of the base stream. -/
def baseXi (l ξ θ : ℝ) : ℝ := deriv (fun s => baseFlat l s θ) ξ

/-- `Ψ_θ` of the base stream. -/
def baseTh (l ξ θ : ℝ) : ℝ := deriv (fun t => baseFlat l ξ t) θ

/-- `Ψ_ξξ + Ψ_θθ` of the base stream. -/
def baseLap (l ξ θ : ℝ) : ℝ := deriv (fun s => baseXi l s θ) ξ + deriv (fun t => baseTh l ξ t) θ

/-- The program's base fields `f[2..6]` (`px·M2, pt·M2, lp·M2, px·M, pt·M`) at `λ = l`, true version. -/
def baseFieldAt (l : ℝ) (m : ℕ) (ξ θ : ℝ) : ℝ :=
  if m = 2 then Real.exp (-2 * ξ) * baseXi l ξ θ
  else if m = 3 then Real.exp (-2 * ξ) * baseTh l ξ θ
  else if m = 4 then Real.exp (-2 * ξ) * baseLap l ξ θ
  else if m = 5 then Real.exp (-ξ) * baseXi l ξ θ
  else if m = 6 then Real.exp (-ξ) * baseTh l ξ θ
  else 0

/-- The program's field `f[m]`, `m < 12`, with the TRUE functions: `f₀ = e^{−ξ}`, `f₁ = e^{ξ}`,
`f₂..f₆` the base fields at `LC`, `f₇..f₁₁ = H0 · ∂_λ (f₂..f₆)` at `LC` (the order-1 Taylor coefficient in
`s = (λ − LC)/H0`). -/
def progField (m : ℕ) (ξ θ : ℝ) : ℂ :=
  if m = 0 then ((Real.exp (-ξ) : ℝ) : ℂ)
  else if m = 1 then ((Real.exp ξ : ℝ) : ℂ)
  else if m ≤ 6 then ((baseFieldAt LC m ξ θ : ℝ) : ℂ)
  else ((H0 * deriv (fun l => baseFieldAt l (m - 5) ξ θ) LC : ℝ) : ℂ)

/-- `√κ`, κ = `rotKappa 1` (`self.k`). -/
def sk : ℂ := ((Real.sqrt (rotKappa 1) : ℝ) : ℂ)

/-- `c = λ_c/√κ`. -/
def cc : ℂ := (LC : ℂ) / sk

/-- `η = −H/λ_c`. -/
def eta : ℂ := -(H0 : ℂ) / LC

/-- `ν` (conjugated on the adjoint side). -/
def nuS (adj : Bool) : ℂ := if adj then conj NU else NU

/-- `ν₁` (conjugated on the adjoint side). -/
def slopeS (adj : Bool) : ℂ := if adj then conj SLOPE else SLOPE

/-- The trial data of side `k`, order `n` at `(ξ, θ)`: `lap, dx, dt` of the stream, `H, Q` and their
derivatives `h(1,0), h(0,1), g(1,0), g(0,1)`. -/
def trialLap (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) (ξ θ : ℝ) : ℂ :=
  lapLP (trialPsi (A.coeff k n)) (pt ξ θ)
def trialDx (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) (ξ θ : ℝ) : ℂ :=
  dξ (trialPsi (A.coeff k n)) (pt ξ θ)
def trialDt (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) (ξ θ : ℝ) : ℂ :=
  dθ (trialPsi (A.coeff k n)) (pt ξ θ)
def auxHv (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) (ξ θ : ℝ) : ℂ :=
  archiveH A k n (pt ξ θ)

/-- The convection terms with base fields `f[l + ·]`, `l = 5 o` (`o = 0`: order (0,0); `o = 1`: (1,0)).
Direct: `P[1] += c f[l+3] lap + c f[l+4] dt`, `P[2] += −c f[l+2] lap − c f[l+4] dx`.
Adjoint: `P[0] += λ_c (f[l+6] dx − f[l+5] dt)`, `P[1] += −c f[l+4] dt`, `P[2] += c f[l+4] dx`. -/
def convTerm (adj : Bool) (o : ℕ) (slot : Fin 3) (lap dx dt : ℂ) (ξ θ : ℝ) : ℂ :=
  let f := fun m => progField (5 * o + m) ξ θ
  if adj then
    ![(LC : ℂ) * (f 6 * dx - f 5 * dt), -cc * f 4 * dt, cc * f 4 * dx] slot
  else
    ![0, cc * (f 3 * lap + f 4 * dt), -cc * (f 2 * lap + f 4 * dx)] slot

/-- The four shifts of `cols`: `A` at (0,0), `D` at (1,0), `B` (mass, times `T`) at (0,1), `η² V[0]` at (2,0). -/
def shiftDeg : Fin 4 → ℕ × ℕ := ![(0, 0), (1, 0), (0, 1), (2, 0)]

/-- The term of shift `s`, slot `slot`, from trial `n` of side `k` (`k = 1` adjoint). -/
def stressTerm (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) (s : Fin 4) (slot : Fin 3)
    (ξ θ : ℝ) : ℂ :=
  let adj : Bool := k = 1
  let lap := trialLap A k n ξ θ
  let dx := trialDx A k n ξ θ
  let dt := trialDt A k n ξ θ
  let H := archiveH A k n
  let Q := archiveQ A k n
  let f := fun m => progField m ξ θ
  match s with
  | 0 => ![f 0 * lap + f 1 * H (pt ξ θ),
          sk⁻¹ * (auxDξ H ξ θ - auxDθ Q ξ θ + nuS adj * dx),
          sk⁻¹ * (auxDθ H ξ θ + auxDξ Q ξ θ + nuS adj * dt)] slot +
        convTerm adj 0 slot lap dx dt ξ θ
  | 1 => ![eta * f 0 * lap, H0 * slopeS adj / sk * dx, H0 * slopeS adj / sk * dt] slot +
        convTerm adj 1 slot lap dx dt ξ θ
  | 2 => ![0, T0 / sk * dx, T0 / sk * dt] slot
  | 3 => ![eta ^ 2 * f 0 * lap, 0, 0] slot

/-- The stress features of monomial `i` (bidegree `degree i`, `i < 13`) on side `k`: the sum over trial
orders `n` and shifts `s` with `degree n + shiftDeg s = degree i` (`R[ii, k] += v`). -/
def stressFlat (A : TrialData.TrialArchive) (k : Fin 2) (i : ℕ) : Flat := fun slot ξ θ =>
  if i < 13 then
    ∑ n : Fin 6, ∑ s : Fin 4,
      if JetData.degree n + shiftDeg s = JetData.degree i then stressTerm A k n s slot ξ θ else 0
  else 0

/-- **The stress columns** `rT A k i` (`k = 0` direct, `k ≥ 1` adjoint), from the true fields. -/
def rT (A : TrialData.TrialArchive) (k i : ℕ) : VK.Feature :=
  flatFeature (stressFlat A (if k = 0 then 0 else 1) i)

/-! ## Controls -/

/-- The bookkeeping of `add`: the (2,0) term of trial order (1,0) lands in monomial 6 = (3,0), and the mass
term of trial order (0,1) lands in monomial 5 = (0,2). -/
theorem shift_table :
    JetData.degree 1 + shiftDeg 3 = JetData.degree 6 ∧
      JetData.degree 2 + shiftDeg 2 = JetData.degree 5 := by
  decide

/-- Control that must fail: a wrong slot of the shift table (monomial 3 = (2,0) instead of 6). -/
theorem ctrl_shift_table : JetData.degree 1 + shiftDeg 3 ≠ JetData.degree 3 := by
  decide

lemma flatFeature_zero : flatFeature (fun _ _ _ => 0) = 0 := by
  have h1 : curlFn (fun _ _ _ => 0) = 0 := funext fun x => by simp [curlFn, atHalf]
  have h2 : velFn (fun _ _ _ => 0) = 0 := funext fun x => by
    ext k; fin_cases k <;> simp [velFn, atHalf]
  have m1 : MemLp (curlFn (fun _ _ _ => 0)) 2 dx := by rw [h1]; exact MemLp.zero
  have m2 : MemLp (velFn (fun _ _ _ => 0)) 2 dx := by rw [h2]; exact MemLp.zero
  rw [flatFeature, dif_pos ⟨m1, m2⟩]
  have e1 : m1.toLp _ = 0 := Lp.ext ((MemLp.coeFn_toLp m1).trans
    (by rw [h1]; exact (Lp.coeFn_zero _ _ _).symm))
  have e2 : m2.toLp _ = 0 := Lp.ext ((MemLp.coeFn_toLp m2).trans
    (by rw [h2]; exact (Lp.coeFn_zero _ _ _).symm))
  rw [e1, e2]
  rfl

/-- Control that must fail: `em` of the control stream is not `flatFeature` of the zero triple, so the
identity `em_streamField` is not satisfied by a degenerate right side. -/
theorem ctrl_em_ne_flat_zero (κ : ℝ) [Fact (0 < κ)] :
    VK.em κ (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ)) ≠ flatFeature (fun _ _ _ => 0) := by
  rw [flatFeature_zero]
  intro h
  have := (VK.em κ).norm_map (VK.toVκ κ (streamField ctrlStream 0 2 ctrl_streamHyp κ))
  rw [h, norm_zero, VK.norm_toVκ] at this
  exact ctrl_streamField_ne_zero κ (norm_eq_zero.1 this.symm)

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.em_streamField
#print axioms Karman.Wake.Stress.trialV_em
#print axioms Karman.Wake.Stress.inner_flatFeature
#print axioms Karman.Wake.Stress.rT
#print axioms Karman.Wake.Stress.shift_table
#print axioms Karman.Wake.Stress.ctrl_shift_table
#print axioms Karman.Wake.Stress.ctrl_em_ne_flat_zero
