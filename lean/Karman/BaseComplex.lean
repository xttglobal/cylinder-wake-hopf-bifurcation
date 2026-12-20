import Karman.BaseBound
import Karman.TransportLinear
import Batteries.Tactic.OpenPrivate

/-! # The complex continuation C(z) of the base field and the frozen transport block

`notes/lean/transport-blocks-spec.md`, "The frozen block".

* `transOpOf b`: the transport operator 𝒯 b of `TransportMap.lean` on E₁ = V_κ, κ = `rotKappa 1`, when b is
  measurable and bounded, else 0. It does not depend on the bound (`transOpOf_eq`); `transOpOf 0 = 0`; it is
  additive and real-homogeneous on bounded measurable fields.
* `transOpC b := transOpOf (re ∘ b) + I • transOpOf (im ∘ b)` for a complex field b; on a real field it is
  `transOpOf` (`transOpC_ofReal`).
* The complex base (namespace `Karman.BaseC`, outside `Karman.Wake` so that the private `axis` of
  `BaseExterior` is not shadowed by `Karman.Wake.axis`): `seriesC`, `fluxC`, …, `matchedC`, the formulas of
  `BaseData`, `BaseExterior`, `BaseFlow` with λ = z complex. The parameter series are the same polynomials in
  z − center (same coefficient words); √λ is `sqrtC z = z^(1/2)` (principal branch); erf is
  `erfC w = 2/√π · w · ∫₀¹ e^{−(s w)²} ds` (`erfC_ofReal`: the real erf on reals). The spatial variables stay
  real. Each piece has an `_ofReal` lemma (for 0 ≤ l where √l enters).
* `Karman.Wake.baseStreamC z`, `Karman.Wake.Base.baseFlowC z`: the stream and C(z) = ∇^⊥Ψ_z − e₁, the
  x-derivatives real Fréchet derivatives of the complex-valued stream (`fderiv ℝ`).
* `baseFlowC_ofReal`: for 0 ≤ l, `baseFlowC l = baseFlow l` (coerced).
* `realW g l`, `frozenW g l z`, `frozenW_centre` (no hypothesis on l).

The private definitions of `BaseData`, `BaseExterior`, `BaseFlow` are reached with Batteries' `open private`;
no data is copied. `harmonic_unfold` restates the body of the private `harmonic` as an `rfl` lemma, because
`_root_.harmonic` makes the bare name ambiguous inside `simp`.

Controls (must fail): `ctrl_erf_without_w` (without the factor w the continuation is 2/√π ≠ erf 0 = 0 at 0) and
`ctrl_sqrt_negative` (at a negative real the principal √ is not the coerced real `Real.sqrt`, which is 0).
-/

noncomputable section
namespace Karman.Wake
open Real MeasureTheory

/-! ## The transport operator of an arbitrary real field -/

open Classical in
/-- 𝒯 b if b is measurable and bounded, else 0. -/
def transOpOf (b : Point → Idx → ℝ) : VK.E₁ →L[ℂ] VK.E₁ :=
  if h : Measurable b ∧ ∃ B : ℝ, ∀ x k, |b x k| ≤ B then
    VK.transOp (rotKappa 1) b h.1 h.2.choose h.2.choose_spec
  else 0

theorem transOpOf_eq {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B) :
    transOpOf b = VK.transOp (rotKappa 1) b hb B hB := by
  have h : Measurable b ∧ ∃ B : ℝ, ∀ x k, |b x k| ≤ B := ⟨hb, B, hB⟩
  rw [transOpOf, dif_pos h]
  exact VK.transOp_congr_ae _ _ _ _ _ (Filter.EventuallyEq.refl _ _)

/-- `transOp` does not depend on the measurability proof or the bound. -/
theorem transOp_bound_irrel {b : Point → Idx → ℝ} (hb hb' : Measurable b) {B B' : ℝ}
    (hB : ∀ x k, |b x k| ≤ B) (hB' : ∀ x k, |b x k| ≤ B') :
    VK.transOp (rotKappa 1) b hb B hB = VK.transOp (rotKappa 1) b hb' B' hB' :=
  VK.transOp_congr_ae _ _ _ _ _ (Filter.EventuallyEq.refl _ _)

theorem transOpOf_zero : transOpOf 0 = 0 := by
  have hm : Measurable (0 : Point → Idx → ℝ) := measurable_const
  have hB : ∀ x k, |(0 : Point → Idx → ℝ) x k| ≤ 0 := fun x k => by simp
  have hm' : Measurable ((0 : ℝ) • (0 : Point → Idx → ℝ)) := hm.const_smul 0
  have hB' : ∀ x k, |((0 : ℝ) • (0 : Point → Idx → ℝ)) x k| ≤ 0 := fun x k => by simp
  rw [transOpOf_eq hm hB]
  have h1 := VK.transOp_smul (rotKappa 1) 0 hm hB hm' hB'
  have h2 : VK.transOp (rotKappa 1) ((0 : ℝ) • (0 : Point → Idx → ℝ)) hm' 0 hB' =
      VK.transOp (rotKappa 1) 0 hm 0 hB :=
    VK.transOp_congr_ae _ _ _ _ _ (Filter.Eventually.of_forall fun x => by simp)
  rw [← h2, h1, Complex.ofReal_zero, zero_smul]

theorem transOpOf_add {b₁ b₂ : Point → Idx → ℝ} (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    {B₁ B₂ : ℝ} (hB₁ : ∀ x k, |b₁ x k| ≤ B₁) (hB₂ : ∀ x k, |b₂ x k| ≤ B₂) :
    transOpOf (b₁ + b₂) = transOpOf b₁ + transOpOf b₂ := by
  have hB : ∀ x k, |(b₁ + b₂) x k| ≤ B₁ + B₂ := fun x k =>
    (abs_add_le _ _).trans (add_le_add (hB₁ x k) (hB₂ x k))
  rw [transOpOf_eq (hb₁.add hb₂) hB, transOpOf_eq hb₁ hB₁, transOpOf_eq hb₂ hB₂]
  exact VK.transOp_add _ hb₁ hb₂ hB₁ hB₂ _ hB

theorem transOpOf_smul (c : ℝ) {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ}
    (hB : ∀ x k, |b x k| ≤ B) : transOpOf (c • b) = (c : ℂ) • transOpOf b := by
  have hB' : ∀ x k, |(c • b) x k| ≤ |c| * B := fun x k => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x k) (abs_nonneg c)
  rw [transOpOf_eq (hb.const_smul c) hB', transOpOf_eq hb hB]
  exact VK.transOp_smul _ c hb hB _ hB'

/-! ## The complexified transport operator -/

/-- 𝒯_ℂ b := 𝒯(Re b) + i 𝒯(Im b). -/
def transOpC (b : Point → Idx → ℂ) : VK.E₁ →L[ℂ] VK.E₁ :=
  transOpOf (fun x k => (b x k).re) + Complex.I • transOpOf (fun x k => (b x k).im)

theorem transOpC_ofReal (b : Point → Idx → ℝ) :
    transOpC (fun x k => (b x k : ℂ)) = transOpOf b := by
  have h1 : (fun x k => ((b x k : ℂ)).re) = b := by funext x k; simp
  have h2 : (fun x k => ((b x k : ℂ)).im) = (0 : Point → Idx → ℝ) := by funext x k; simp
  rw [transOpC, h1, h2, transOpOf_zero, smul_zero, add_zero]

theorem transOpC_zero : transOpC 0 = 0 := by
  have h : (0 : Point → Idx → ℂ) = fun x k => ((0 : Point → Idx → ℝ) x k : ℂ) := by
    funext x k; simp
  rw [h, transOpC_ofReal, transOpOf_zero]

end Karman.Wake

/-! ## The complex base field

In a namespace outside `Karman.Wake`, so that the opened private `axis` of `BaseExterior` is not shadowed by
`Karman.Wake.axis`. -/

namespace Karman.BaseC
open Real Karman.Wake.Base

open private dyadic splineWords exteriorWords series exteriorSeries rowField pairIndex from Karman.BaseData
open private erf erfc amplitude elementary phase harmonic axis axisSecond raw adjusted polynomialPacket
  from Karman.BaseExterior
open private basis radialKnot angularBasis from Karman.BaseFlow
open private b from Karman.BaseExterior

/-- The parameter series of `BaseData` at complex λ = z: the same polynomials in z − center. -/
def seriesC (z : ℂ) (col : ℕ) : ℂ :=
  ∑ k ∈ Finset.range 6, (dyadic splineWords (6 * col + k) : ℂ) * (z - center) ^ k

def exteriorSeriesC (z : ℂ) (col : ℕ) : ℂ :=
  ∑ k ∈ Finset.range 7, (dyadic exteriorWords (7 * col + k) : ℂ) * ((z - center) / width) ^ k

def fluxC (z : ℂ) : ℂ := seriesC z 0
def foldedC (z : ℂ) (i j : ℕ) : ℂ := seriesC z (rowField i 2 + j)
def slopeC (z : ℂ) : ℂ := exteriorSeriesC z 0
def potentialC (z : ℂ) (j k : ℕ) : ℂ := exteriorSeriesC z (1 + pairIndex j k)
def profileCoeffC (z : ℂ) (j k n : ℕ) : ℂ := exteriorSeriesC z (15 + 95 * (pairIndex j k - 1) + n)

theorem seriesC_ofReal (l : ℝ) (col : ℕ) : seriesC (l : ℂ) col = (series l col : ℂ) := by
  simp only [seriesC, series]; push_cast; rfl

theorem exteriorSeriesC_ofReal (l : ℝ) (col : ℕ) :
    exteriorSeriesC (l : ℂ) col = (exteriorSeries l col : ℂ) := by
  simp only [exteriorSeriesC, exteriorSeries]; push_cast; rfl

theorem fluxC_ofReal (l : ℝ) : fluxC (l : ℂ) = (flux l : ℂ) := seriesC_ofReal l 0
theorem foldedC_ofReal (l : ℝ) (i j : ℕ) : foldedC (l : ℂ) i j = (folded l i j : ℂ) :=
  seriesC_ofReal l _
theorem slopeC_ofReal (l : ℝ) : slopeC (l : ℂ) = (slope l : ℂ) := exteriorSeriesC_ofReal l 0
theorem potentialC_ofReal (l : ℝ) (j k : ℕ) : potentialC (l : ℂ) j k = (potential l j k : ℂ) :=
  exteriorSeriesC_ofReal l _
theorem profileCoeffC_ofReal (l : ℝ) (j k n : ℕ) :
    profileCoeffC (l : ℂ) j k n = (profileCoeff l j k n : ℂ) := exteriorSeriesC_ofReal l _

/-- Complex error function, erfC w = 2/√π · w · ∫₀¹ e^{−(s w)²} ds. -/
def erfC (w : ℂ) : ℂ :=
  ((2 / √π : ℝ) : ℂ) * w * ∫ s in (0 : ℝ)..1, Complex.exp (-(((s : ℂ) * w) ^ 2))

def erfcC (w : ℂ) : ℂ := 1 - erfC w

/-- Principal square root. -/
def sqrtC (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

theorem erfC_ofReal (y : ℝ) : erfC (y : ℂ) = (erf y : ℂ) := by
  have hint : (∫ s in (0 : ℝ)..1, Complex.exp (-(((s : ℂ) * (y : ℂ)) ^ 2))) =
      ((∫ s in (0 : ℝ)..1, Real.exp (-((s * y) ^ 2)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ => ?_
    push_cast; rfl
  have hsub : y * (∫ s in (0 : ℝ)..1, Real.exp (-((s * y) ^ 2))) =
      ∫ s in (0 : ℝ)..y, Real.exp (-(s ^ 2)) := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [intervalIntegral.integral_comp_mul_right (fun s => Real.exp (-(s ^ 2))) hy, zero_mul,
        one_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
  rw [erfC, hint, erf, ← hsub]
  push_cast
  ring

theorem erfcC_ofReal (y : ℝ) : erfcC (y : ℂ) = (erfc y : ℂ) := by
  rw [erfcC, erfC_ofReal, erfc]; push_cast; rfl

theorem sqrtC_ofReal {l : ℝ} (hl : 0 ≤ l) : sqrtC (l : ℂ) = (√l : ℂ) := by
  rw [sqrtC, Real.sqrt_eq_rpow, Complex.ofReal_cpow hl]
  push_cast; rfl


def amplitudeC (z : ℂ) : ℂ := fluxC z ^ 2 / (4 * (π : ℂ) * z * sqrtC z)

theorem amplitudeC_ofReal {l : ℝ} (hl : 0 ≤ l) : amplitudeC (l : ℂ) = (amplitude l : ℂ) := by
  rw [amplitudeC, fluxC_ofReal, sqrtC_ofReal hl, amplitude]; push_cast; rfl

/-- `elementary` with the variable y = √λ θ/(2t) kept as an argument. -/
def elementaryCore (z : ℂ) (ξ θ t : ℝ) (y : ℂ) : ℂ :=
  let g := Complex.exp (-(y ^ 2))
  let w₀ := -fluxC z * erfcC y / (2 * z)
  let w₁ := amplitudeC z * ((√(π / 2) : ℂ) * erfcC ((√2 : ℂ) * y) + (√π : ℂ) / 2 * g * erfC y)
  let w₂₁ := slopeC z * y * g
  ((1 - rise (π / 4) (π / 2) θ : ℝ) : ℂ) * (w₀ + (t : ℂ) * w₁ + (t : ℂ) ^ 2 * (ξ : ℂ) * w₂₁)

def elementaryC (z : ℂ) (ξ θ t : ℝ) : ℂ :=
  elementaryCore z ξ θ t (sqrtC z * (θ : ℂ) / (2 * (t : ℂ)))

theorem elementaryC_ofReal {l : ℝ} (hl : 0 ≤ l) (ξ θ t : ℝ) :
    elementaryC (l : ℂ) ξ θ t = (elementary l ξ θ t : ℂ) := by
  have hy : sqrtC (l : ℂ) * (θ : ℂ) / (2 * (t : ℂ)) = ((√l * θ / (2 * t) : ℝ) : ℂ) := by
    rw [sqrtC_ofReal hl]; push_cast; rfl
  have h2 : ((√2 : ℝ) : ℂ) * ((√l * θ / (2 * t) : ℝ) : ℂ) = ((√2 * (√l * θ / (2 * t)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [elementaryC, hy]
  simp only [elementaryCore, elementary, h2, erfC_ofReal, erfcC_ofReal, fluxC_ofReal,
    amplitudeC_ofReal hl, slopeC_ofReal]
  push_cast
  rfl

def harmonicC (z : ℂ) (ξ θ t : ℝ) : ℂ :=
  let w : ℂ := (ξ : ℂ) + Complex.I * ((θ - π : ℝ) : ℂ)
  let h₀ := fluxC z * ((1 - θ / π : ℝ) : ℂ) / (2 * z)
  let h₁ := -amplitudeC z * (√(π / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)
  h₀ + (t : ℂ) * h₁ + ∑ j ∈ Finset.Ico (2 : ℕ) 7,
    let rot := Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ) / 2)
    (t : ℂ) ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
      potentialC z j m * (((rot * phase j * w ^ m).re : ℝ) : ℂ)

/-- The definition of the private `harmonic` (named here because `_root_.harmonic` shadows it in `simp`). -/
theorem harmonic_unfold (l ξ θ t : ℝ) : harmonic l ξ θ t =
    (let z : ℂ := (ξ : ℂ) + Complex.I * ((θ - π : ℝ) : ℂ)
    let h₀ := flux l * (1 - θ / π) / (2 * l)
    let h₁ := -amplitude l * √(π / 2) * Real.cos (θ / 2)
    h₀ + t * h₁ + ∑ j ∈ Finset.Ico (2 : ℕ) 7,
      let rot := Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ) / 2)
      t ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
        potential l j m * (rot * phase j * z ^ m).re) := rfl

theorem harmonicC_ofReal {l : ℝ} (hl : 0 ≤ l) (ξ θ t : ℝ) :
    harmonicC (l : ℂ) ξ θ t = (harmonic l ξ θ t : ℂ) := by
  simp only [harmonicC, harmonic_unfold, fluxC_ofReal, amplitudeC_ofReal hl, potentialC_ofReal]
  push_cast
  rfl

def axisC (z : ℂ) (j k : ℕ) : ℂ :=
  if j = 0 then (if k = 0 then fluxC z / (2 * z) else 0)
  else if j = 1 then (if k = 0 then -amplitudeC z * (√(π / 2) : ℂ) else 0)
  else if j ≤ 6 then
    ∑ m ∈ Finset.Ico k (j / 2 + 1),
      potentialC z j m * (Nat.choose m k : ℂ) *
        (((phase j * (-Complex.I * (π : ℂ)) ^ (m - k)).re : ℝ) : ℂ)
  else 0

theorem axisC_ofReal {l : ℝ} (hl : 0 ≤ l) (j k : ℕ) : axisC (l : ℂ) j k = (axis l j k : ℂ) := by
  simp only [axisC, axis]
  split_ifs <;> (try simp only [fluxC_ofReal, amplitudeC_ofReal hl, potentialC_ofReal]) <;> push_cast <;> (try rfl)

def axisSecondC (z : ℂ) (i k : ℕ) : ℂ :=
  (i : ℂ) ^ 2 / 4 * axisC z i k -
    (i : ℂ) * (k + 1 : ℂ) * axisC z i (k + 1) +
    (k + 1 : ℂ) * (k + 2 : ℂ) * axisC z i (k + 2)

theorem axisSecondC_ofReal {l : ℝ} (hl : 0 ≤ l) (i k : ℕ) :
    axisSecondC (l : ℂ) i k = (axisSecond l i k : ℂ) := by
  simp only [axisSecondC, axisSecond, axisC_ofReal hl]
  push_cast
  rfl

def rawC (z : ℂ) (j k : ℕ) (weight : ℕ → ℝ) : ℂ :=
  if j ≤ 6 then ∑ n ∈ Finset.range 95, profileCoeffC z j k n * (weight n : ℂ) else 0

theorem rawC_ofReal (l : ℝ) (j k : ℕ) (weight : ℕ → ℝ) :
    rawC (l : ℂ) j k weight = (raw l j k weight : ℂ) := by
  simp only [rawC, raw]
  split_ifs
  · simp only [profileCoeffC_ofReal]; push_cast; rfl
  · simp

def adjustedC (z : ℂ) (v : ℝ) (j k : ℕ) : ℂ :=
  let w := rawC z j k fun n => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (2 * v / 9 - 1)
  let w₀ := rawC z j k fun n => (-1 : ℝ) ^ n
  let w₂ := rawC z j k fun n =>
    (-1 : ℝ) ^ n * 4 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 243
  let c₀ := -axisC z j k - w₀
  let c₂ := axisSecondC z (j - 2) k / (b : ℂ) ^ 2 - w₂
  w + (c₀ * ((1 + v ^ 2 : ℝ) : ℂ) + c₂ * (v : ℂ) ^ 2 / 2) * (Real.exp (-(v ^ 2)) : ℂ)

theorem adjustedC_ofReal {l : ℝ} (hl : 0 ≤ l) (v : ℝ) (j k : ℕ) :
    adjustedC (l : ℂ) v j k = (adjusted l v j k : ℂ) := by
  simp only [adjustedC, adjusted, rawC_ofReal, axisC_ofReal hl, axisSecondC_ofReal hl]
  push_cast
  rfl

def polynomialPacketC (z : ℂ) (ξ θ t : ℝ) : ℂ :=
  let v := b * θ / t
  ((1 - rise 7 9 v : ℝ) : ℂ) * ∑ j ∈ Finset.Ico (2 : ℕ) 9,
    let degree := if j ≤ 6 then j / 2 else (j - 2) / 2
    (t : ℂ) ^ j * ∑ k ∈ Finset.range (degree + 1),
      if j = 2 ∧ k = 1 then 0 else (ξ : ℂ) ^ k * adjustedC z v j k

theorem polynomialPacketC_ofReal {l : ℝ} (hl : 0 ≤ l) (ξ θ t : ℝ) :
    polynomialPacketC (l : ℂ) ξ θ t = (polynomialPacket l ξ θ t : ℂ) := by
  simp only [polynomialPacketC, polynomialPacket, adjustedC_ofReal hl, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_pow, apply_ite Complex.ofReal, Complex.ofReal_zero]

/-- H + W at complex λ = z; the spatial variables are real. -/
def exteriorC (z : ℂ) (ξ θ : ℝ) : ℂ :=
  let t := Real.exp (-ξ / 2)
  harmonicC z ξ θ t + elementaryC z ξ θ t + polynomialPacketC z ξ θ t

theorem exteriorC_ofReal {l : ℝ} (hl : 0 ≤ l) (ξ θ : ℝ) :
    exteriorC (l : ℂ) ξ θ = (exterior l ξ θ : ℂ) := by
  simp only [exteriorC, Karman.Wake.Base.exterior, harmonicC_ofReal hl, elementaryC_ofReal hl,
    polynomialPacketC_ofReal hl, Complex.ofReal_add]

def interiorC (z : ℂ) (ξ θ : ℝ) : ℂ :=
  let s := ∑ i ∈ Finset.Ico (2 : ℕ) 186,
    (basis radialKnot ξ 12 i : ℂ) * ∑ j ∈ Finset.range (spans i), foldedC z i j * (angularBasis i j θ : ℂ)
  s - (((1 + 2 * ξ) * Real.exp (-ξ) * Real.sin θ : ℝ) : ℂ)

theorem interiorC_ofReal (l ξ θ : ℝ) : interiorC (l : ℂ) ξ θ = (interior l ξ θ : ℂ) := by
  simp only [interiorC, Karman.Wake.Base.interior, foldedC_ofReal, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul]

def matchedC (z : ℂ) (ξ θ : ℝ) : ℂ :=
  let χ := rise (bx 167) (bx 174) ξ
  ((1 - χ : ℝ) : ℂ) * interiorC z ξ θ + (χ : ℂ) * exteriorC z ξ θ

theorem matchedC_ofReal {l : ℝ} (hl : 0 ≤ l) (ξ θ : ℝ) :
    matchedC (l : ℂ) ξ θ = (matched l ξ θ : ℂ) := by
  simp only [matchedC, Karman.Wake.Base.matched, interiorC_ofReal, exteriorC_ofReal hl, Complex.ofReal_add,
    Complex.ofReal_mul]

end Karman.BaseC

namespace Karman.Wake
open Real MeasureTheory

/-- The total stream at complex λ = z, extended by zero in the disc (`baseStream` with λ = z). -/
def baseStreamC (z : ℂ) (x : ℝ × ℝ) : ℂ :=
  let r := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
  if r ≤ 1 then 0 else
    let θ := Real.arccos (x.1 / r)
    let p := Karman.BaseC.matchedC z (Real.log r) θ
    (x.2 : ℂ) + (if x.2 < 0 then -p else p)

/-- C(z) = ∇^⊥ Ψ_z − e₁, x-derivatives real Fréchet derivatives of the complex stream. -/
def Base.baseFlowC (z : ℂ) (x : ℝ × ℝ) (i : Fin 2) : ℂ :=
  if i = 0 then fderiv ℝ (baseStreamC z) x (0, 1) - 1
  else -fderiv ℝ (baseStreamC z) x (1, 0)

theorem baseStreamC_ofReal {l : ℝ} (hl : 0 ≤ l) :
    baseStreamC (l : ℂ) = fun x => (baseStream l x : ℂ) := by
  funext x
  simp only [baseStreamC, baseStream]
  split_ifs <;> simp [Karman.BaseC.matchedC_ofReal hl]

/-- The real Fréchet derivative commutes with the coercion ℝ → ℂ (both sides 0 off differentiability). -/
theorem fderiv_ofReal_comp (f : ℝ × ℝ → ℝ) (x v : ℝ × ℝ) :
    fderiv ℝ (fun y => (f y : ℂ)) x v = (fderiv ℝ f x v : ℂ) := by
  by_cases h : DifferentiableAt ℝ f x
  · have hd : HasFDerivAt (fun y => (f y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt
    rw [hd.fderiv]
    rfl
  · have h' : ¬ DifferentiableAt ℝ (fun y => (f y : ℂ)) x := fun hd => by
      have := Complex.reCLM.differentiableAt.comp x hd
      exact h (by simpa [Function.comp_def] using this)
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
    simp

theorem baseFlowC_ofReal {l : ℝ} (hl : 0 ≤ l) :
    Base.baseFlowC (l : ℂ) = fun x k => (baseFlow l x k : ℂ) := by
  funext x k
  simp only [Base.baseFlowC, baseFlow, baseStreamC_ofReal hl, fderiv_ofReal_comp]
  split_ifs <;> push_cast <;> rfl

/-! ## The real and frozen transport blocks -/

/-- W(l) = 𝒯(e₁ + C(l)) + 𝒯ᵒ(g), g a parameter (the steady correction); the pencil multiplies W by λ_c. -/
def realW (g : Point → Idx → ℝ) (l : ℝ) : VK.E₁ →L[ℂ] VK.E₁ :=
  baseTransport l + transOpOf g

/-- W_f(l, z) = W(l) + 𝒯_ℂ(C(z) − C(l)). -/
def frozenW (g : Point → Idx → ℝ) (l : ℝ) (z : ℂ) : VK.E₁ →L[ℂ] VK.E₁ :=
  realW g l + transOpC (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k)

theorem frozenW_centre (g : Point → Idx → ℝ) (l : ℝ) : frozenW g l (l : ℂ) = realW g l := by
  have h : (fun x k => Base.baseFlowC (l : ℂ) x k - Base.baseFlowC (l : ℂ) x k) =
      (0 : Point → Idx → ℂ) := by
    funext x k; simp
  rw [frozenW, h, transOpC_zero, add_zero]

/-! ## Controls (must fail) -/

/-- Without the factor w the continuation of erf is wrong: at 0 it is 2/√π, while erf 0 = 0. -/
theorem ctrl_erf_without_w :
    ((2 / √π : ℝ) : ℂ) * (∫ s in (0 : ℝ)..1, Complex.exp (-(((s : ℂ) * 0) ^ 2))) ≠
      ((2 / √π * ∫ s in (0 : ℝ)..0, Real.exp (-(s ^ 2)) : ℝ) : ℂ) := by
  have hπ : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Complex.exp_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    Complex.ofReal_one, mul_one, intervalIntegral.integral_same]
  intro h
  exact div_ne_zero two_ne_zero hπ.ne' (Complex.ofReal_injective h)

/-- At a negative real the principal square root is not the coerced `Real.sqrt` (which is 0 there):
`sqrtC_ofReal` needs 0 ≤ l. -/
theorem ctrl_sqrt_negative : Karman.BaseC.sqrtC ((-1 : ℝ) : ℂ) ≠ ((√(-1 : ℝ) : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_zero'.2 (by norm_num), Complex.ofReal_zero, Karman.BaseC.sqrtC, Ne,
    Complex.cpow_eq_zero_iff]
  norm_num

end Karman.Wake

#print axioms Karman.Wake.transOpOf_eq
#print axioms Karman.Wake.transOp_bound_irrel
#print axioms Karman.Wake.transOpOf_zero
#print axioms Karman.Wake.transOpOf_add
#print axioms Karman.Wake.transOpOf_smul
#print axioms Karman.Wake.transOpC_ofReal
#print axioms Karman.Wake.transOpC_zero
#print axioms Karman.BaseC.erfC_ofReal
#print axioms Karman.BaseC.sqrtC_ofReal
#print axioms Karman.BaseC.exteriorC_ofReal
#print axioms Karman.BaseC.interiorC_ofReal
#print axioms Karman.BaseC.matchedC_ofReal
#print axioms Karman.Wake.baseStreamC_ofReal
#print axioms Karman.Wake.fderiv_ofReal_comp
#print axioms Karman.Wake.baseFlowC_ofReal
#print axioms Karman.Wake.frozenW_centre
#print axioms Karman.Wake.ctrl_erf_without_w
#print axioms Karman.Wake.ctrl_sqrt_negative
