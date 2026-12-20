import Karman.FrozenHolo
import Karman.MoveSw8
import Karman.BaseBound

/-!
# The complex transport 𝒯_ℂ(β) on trial fields

For a complex field β = Re β + i Im β with essentially bounded parts (`EssBC`),
`transOpCAE β = transOpAE (Re β) + i·transOpAE (Im β)`. On trial fields z, v:

  ⟨z, 𝒯_ℂ(β) v⟩ = −∫ Σ_{i,k} conj(∂_i z_k)(β_i v_k + v_i β_k) dx      (`inner_transOpCAE_toVκ`),

from `inner_transOp_toVκ` for the real and imaginary parts and linearity of the inner product and the integral.

**The pointwise constant for complex β.** For a trace-free G (div-free z) the pairing sees only sym G and the
trace-free part T of β⊗v + v⊗β, and (exact identity, `tfMC_sq_eq`)

  |T|² = 2|β|²|v|² + 8 D E,   D = Re β₀ Im β₁ − Re β₁ Im β₀,  E = Re v₀ Im v₁ − Re v₁ Im v₀,

so |T|² ≤ 2 N(β)²|v|² with N(β)² = |β|² + 2|D| (`nucSq`; N(β) is the trace norm σ₁ + σ₂ of the real 2×2 matrix
[Re β, Im β], equal to |β| for real β, and ≤ √2 |β| always, `nucSq_le_two`). This is sharp pointwise: for
β = v = (1, i), D = E = 1 and |T|² = 16 = 4|β|²|v|², so with the Euclidean norm alone the pointwise constant is
√2 times the real one, and a factor-1 bound in |β| is not obtainable by this (pointwise Cauchy–Schwarz) route.
With N(β) in place of |β| every real bound of `MoveBounds`/`MoveTrial`/`MoveSw8` holds verbatim with factor 1.
-/

noncomputable section
namespace Karman.Wake.Move
open Complex

/-! ## Pointwise algebra -/

/-- N(b)² = |b|² + 2|Re b₀ Im b₁ − Re b₁ Im b₀| (the square of the trace norm of [Re b, Im b]). -/
def nucSq (b : Fin 2 → ℂ) : ℝ :=
  ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + 2 * |(b 0).re * (b 1).im - (b 1).re * (b 0).im|

lemma nucSq_nonneg (b : Fin 2 → ℂ) : 0 ≤ nucSq b := by unfold nucSq; positivity

lemma sq_norm_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; ring

lemma two_abs_det_le (p q r s : ℝ) : 2 * |p * s - r * q| ≤ p ^ 2 + q ^ 2 + (r ^ 2 + s ^ 2) := by
  rcases abs_cases (p * s - r * q) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    nlinarith [sq_nonneg (p - s), sq_nonneg (r + q), sq_nonneg (p + s), sq_nonneg (r - q)]

/-- N(b)² ≤ 2|b|². -/
lemma nucSq_le_two (b : Fin 2 → ℂ) : nucSq b ≤ 2 * (‖b 0‖ ^ 2 + ‖b 1‖ ^ 2) := by
  have h := two_abs_det_le (b 0).re (b 0).im (b 1).re (b 1).im
  unfold nucSq
  rw [sq_norm_re_im (b 0), sq_norm_re_im (b 1)] at *
  linarith

/-- For real b, N(b)² = |b|². -/
lemma nucSq_ofReal (b : Fin 2 → ℝ) : nucSq (fun k => (b k : ℂ)) = ‖(b 0 : ℂ)‖ ^ 2 + ‖(b 1 : ℂ)‖ ^ 2 := by
  simp [nucSq]

/-- Trace-free part of `b⊗x + x⊗b` for complex b. -/
def tfMC (b x : Fin 2 → ℂ) (p : Fin 2 × Fin 2) : ℂ :=
  (b p.1 * x p.2 + x p.1 * b p.2) - (if p.1 = p.2 then b 0 * x 0 + b 1 * x 1 else 0)

theorem pair_eqC (G : Fin 2 × Fin 2 → ℂ) (hG : G (0, 0) + G (1, 1) = 0) (b x : Fin 2 → ℂ) :
    (∑ p : Fin 2 × Fin 2, (starRingEnd ℂ) (G p) * (b p.1 * x p.2 + x p.1 * b p.2))
      = ∑ p : Fin 2 × Fin 2, (starRingEnd ℂ) (symM G p) * tfMC b x p := by
  have h11 : G (1, 1) = -G (0, 0) := by linear_combination hG
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, symM, tfMC, h11, map_add, map_neg, map_div₀,
    map_ofNat]
  simp
  ring

theorem tfMC_sq_eq (b x : Fin 2 → ℂ) :
    ∑ p : Fin 2 × Fin 2, ‖tfMC b x p‖ ^ 2 =
      2 * (‖b 0‖ ^ 2 + ‖b 1‖ ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) +
        8 * ((b 0).re * (b 1).im - (b 1).re * (b 0).im) *
          ((x 0).re * (x 1).im - (x 1).re * (x 0).im) := by
  simp only [← normSq_eq_norm_sq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, tfMC]
  simp only [normSq_apply, Fin.isValue, if_true, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]
  simp
  ring

theorem tfMC_sq_le (b x : Fin 2 → ℂ) :
    ∑ p : Fin 2 × Fin 2, ‖tfMC b x p‖ ^ 2 ≤ 2 * nucSq b * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
  rw [tfMC_sq_eq]
  unfold nucSq
  have hE := two_abs_det_le (x 0).re (x 0).im (x 1).re (x 1).im
  rw [← sq_norm_re_im (x 0), ← sq_norm_re_im (x 1)] at hE
  set D := (b 0).re * (b 1).im - (b 1).re * (b 0).im
  set E := (x 0).re * (x 1).im - (x 1).re * (x 0).im
  have h1 : D * E ≤ |D| * |E| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |D| * (2 * |E|) ≤ |D| * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hE (abs_nonneg _)
  nlinarith [h1, h2]

/-- **Control: the Euclidean factor-1 bound fails pointwise.** At b = x = (1, i), |T|² = 16 > 8 = 2|b|²|x|². -/
theorem tfMC_sq_not_eucl : ¬ ∀ b x : Fin 2 → ℂ,
    ∑ p : Fin 2 × Fin 2, ‖tfMC b x p‖ ^ 2 ≤ 2 * (‖b 0‖ ^ 2 + ‖b 1‖ ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
  intro h
  have h1 := h ![1, Complex.I] ![1, Complex.I]
  rw [tfMC_sq_eq] at h1
  norm_num [Matrix.cons_val_one, Matrix.head_cons] at h1

/-- Pointwise pairing bound for complex b: for `G` with `G 0 0 + G 1 1 = 0`,
`|Σ conj(G p)·(b⊗x + x⊗b) p|² ≤ 2 |sym G|² N(b)² |x|²`. -/
theorem pair_sq_leC (G : Fin 2 × Fin 2 → ℂ) (hG : G (0, 0) + G (1, 1) = 0) (b x : Fin 2 → ℂ) :
    ‖∑ p : Fin 2 × Fin 2, (starRingEnd ℂ) (G p) * (b p.1 * x p.2 + x p.1 * b p.2)‖ ^ 2
      ≤ 2 * (∑ p : Fin 2 × Fin 2, ‖symM G p‖ ^ 2) * (nucSq b * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)) := by
  rw [pair_eqC G hG]
  let a : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 (symM G)
  let c : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 (tfMC b x)
  have hi : inner ℂ a c = ∑ p : Fin 2 × Fin 2, (starRingEnd ℂ) (symM G p) * tfMC b x p := by
    simp only [a, c, PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [mul_comm]
  have ha : ‖a‖ ^ 2 = ∑ p : Fin 2 × Fin 2, ‖symM G p‖ ^ 2 := by
    simp [a, EuclideanSpace.norm_sq_eq]
  have hc : ‖c‖ ^ 2 = ∑ p : Fin 2 × Fin 2, ‖tfMC b x p‖ ^ 2 := by
    simp [c, EuclideanSpace.norm_sq_eq]
  rw [← hi]
  have h := norm_inner_le_norm (𝕜 := ℂ) a c
  have h2 : ‖inner ℂ a c‖ ^ 2 ≤ (‖a‖ * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, ha, hc] at h2
  have h3 := tfMC_sq_le b x
  have hA : 0 ≤ ∑ p : Fin 2 × Fin 2, ‖symM G p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ _ := h2
    _ ≤ (∑ p : Fin 2 × Fin 2, ‖symM G p‖ ^ 2) * (2 * nucSq b * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 hA
    _ = _ := by ring

namespace Sym
open MeasureTheory Karman.Wake.VK Filter
open scoped ComplexConjugate

/-- Pointwise, at a point where y is divergence-free:
‖Σ conj(∂y)·(β⊗u + u⊗β)‖ ≤ (√2|sym∇y|)·(N(β)|u|). -/
lemma pair_ptC (y u : Field ℂ) (β : Point → Idx → ℂ) (x : Point)
    (hdiv : partialD 0 y x 0 + partialD 1 y x 1 = 0) :
    ‖∑ i : Idx, ∑ k : Idx, conj (partialD i y x k) * (β x i * u x k + u x i * β x k)‖ ≤
      (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2)) *
        (Real.sqrt (nucSq (β x)) * Real.sqrt (‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2)) := by
  have h := pair_sq_leC (fun p => partialD p.1 y x p.2) hdiv (β x) (u x)
  have hs : (∑ p : Idx × Idx, ‖symM (fun p => partialD p.1 y x p.2) p‖ ^ 2) =
      ∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2 := by
    rw [Fintype.sum_prod_type]; rfl
  have hl : (∑ i : Idx, ∑ k : Idx, conj (partialD i y x k) * (β x i * u x k + u x i * β x k)) =
      ∑ p : Idx × Idx, conj (partialD p.1 y x p.2) * (β x p.1 * u x p.2 + u x p.1 * β x p.2) := by
    rw [Fintype.sum_prod_type]
  rw [hs] at h
  rw [hl]
  have hS0 : 0 ≤ ∑ i : Idx, ∑ k : Idx, ‖symD y x i k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN0 : 0 ≤ nucSq (β x) := nucSq_nonneg _
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_mul hN0,
    ← Real.sqrt_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hS0)]
  exact Real.le_sqrt_of_sq_le h

/-! ## Integrability -/

lemma integrable_dx_of_ae_bound {E : Type*} [NormedAddCommGroup E] {h : Point → E}
    (hm : AEStronglyMeasurable h dx) {C : ℝ} (hb : ∀ᵐ x ∂dx, ‖h x‖ ≤ C) {K : Set Point}
    (hK : IsCompact K) (h0 : ∀ x ∉ K, h x = 0) : Integrable h dx := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := K)
    (fun x hx => by by_contra hxK; exact hx (h0 x hxK))]
  exact IntegrableOn.of_bound ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top) hm.restrict C
    (ae_restrict_of_ae hb)

/-- The integrand of ⟨z, 𝒯_ℂ(β) v⟩ (up to the sign). -/
def pairC (z v : Field ℂ) (β : Point → Idx → ℂ) (x : Point) : ℂ :=
  ∑ i : Idx, ∑ k : Idx, conj (partialD i z x k) * (β x i * v x k + v x i * β x k)

lemma measurable_pairC (z : Field ℂ) {v : Field ℂ} (hv : Continuous v) {β : Point → Idx → ℂ}
    (hβ : Measurable β) : Measurable (pairC z v β) := by
  unfold pairC
  have hb : ∀ j, Measurable fun x => β x j := fun j => (measurable_pi_apply j).comp hβ
  have hvj : ∀ j, Measurable fun x => v x j := fun j => ((continuous_apply j).comp hv).measurable
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
  exact (Complex.continuous_conj.measurable.comp (measurable_partialD z i k)).mul
    (((hb i).mul (hvj k)).add ((hvj i).mul (hb k)))

lemma integrable_pairC {z v : Field ℂ} (hz : LipSol z) (hv : LipSol v) {β : Point → Idx → ℂ}
    (hβ : Measurable β) {B : ℝ} (hB : ∀ᵐ x ∂dx, ∀ k, ‖β x k‖ ≤ B) : Integrable (pairC z v β) dx := by
  obtain ⟨C, hC⟩ := hz.bound_partialD
  obtain ⟨CU, hCU⟩ := hv.bound
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 (0, 0))
  have hCU0 : 0 ≤ CU := (norm_nonneg _).trans (hCU 0 (0, 0))
  refine integrable_dx_of_ae_bound (measurable_pairC z hv.continuous hβ).aestronglyMeasurable
    (C := 4 * (C * (2 * (|B| * CU)))) ?_ hv.2.1 (fun x hx => ?_)
  · filter_upwards [hB] with x hx
    have hB' : ∀ k, ‖β x k‖ ≤ |B| := fun k => (hx k).trans (le_abs_self B)
    have hterm : ∀ i k, ‖conj (partialD i z x k) * (β x i * v x k + v x i * β x k)‖ ≤
        C * (2 * (|B| * CU)) := by
      intro i k
      rw [norm_mul, Complex.norm_conj]
      refine mul_le_mul (hC i k x) ?_ (norm_nonneg _) hC0
      calc ‖β x i * v x k + v x i * β x k‖ ≤ ‖β x i‖ * ‖v x k‖ + ‖v x i‖ * ‖β x k‖ := by
            rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
        _ ≤ |B| * CU + CU * |B| :=
            add_le_add (mul_le_mul (hB' i) (hCU k x) (norm_nonneg _) (abs_nonneg _))
              (mul_le_mul (hCU i x) (hB' k) (norm_nonneg _) hCU0)
        _ = 2 * (|B| * CU) := by ring
    unfold pairC
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm i k).trans (le_of_eq ?_)
    simp only [Fin.sum_univ_two]
    ring
  · have h0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [pairC, h0]

/-! ## The pairing identity -/

/-- **Complex pairing identity on trial fields.** For β with essentially bounded real and imaginary parts:
⟨z, 𝒯_ℂ(β) v⟩ = −∫ Σ_{i,k} conj(∂_i z_k)(β_i v_k + v_i β_k) dx. -/
theorem inner_transOpCAE_toVκ {β : Point → Idx → ℂ} (hβ : EssBC β) (v z : TestSol (rotKappa 1)) :
    inner ℂ (toVκ (rotKappa 1) z) (transOpCAE β (toVκ (rotKappa 1) v)) =
      -∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i z.val x k) *
        (β x i * v.val x k + v.val x i * β x k) ∂dx := by
  have key : ∀ b : Point → Idx → ℝ, EssB b →
      inner ℂ (toVκ (rotKappa 1) z) (transOpAE b (toVκ (rotKappa 1) v)) =
        -∫ x, pairC z.val v.val (fun x k => (b x k : ℂ)) x ∂dx := by
    intro b hb
    obtain ⟨b₀, hb₀, B₀, hB₀, e, t⟩ := essB_rep hb
    rw [t, inner_transOp_toVκ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [e] with x hx
    simp only [pairC, hx]
  obtain ⟨hm, B, hB⟩ := hβ
  have hre : EssB (fun x k => (β x k).re) := essB_re ⟨hm, B, hB⟩
  have him : EssB (fun x k => (β x k).im) := essB_im ⟨hm, B, hB⟩
  have hmc : ∀ f : ℂ → ℝ, Measurable f → Measurable (fun x (k : Idx) => ((f (β x k) : ℝ) : ℂ)) :=
    fun f hf => measurable_pi_lambda _ fun k =>
      Complex.continuous_ofReal.measurable.comp (hf.comp ((measurable_pi_apply k).comp hm))
  have iR : Integrable (pairC z.val v.val (fun x k => ((β x k).re : ℂ))) dx := by
    refine integrable_pairC z.lip v.lip (hmc _ Complex.measurable_re) (B := B) ?_
    filter_upwards [hB] with x hx k
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hx k)
  have iI : Integrable (pairC z.val v.val (fun x k => ((β x k).im : ℂ))) dx := by
    refine integrable_pairC z.lip v.lip (hmc _ Complex.measurable_im) (B := B) ?_
    filter_upwards [hB] with x hx k
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hx k)
  have hpt : ∀ x, pairC z.val v.val (fun x k => ((β x k).re : ℂ)) x +
      Complex.I * pairC z.val v.val (fun x k => ((β x k).im : ℂ)) x =
      ∑ i : Idx, ∑ k : Idx, conj (partialD i z.val x k) * (β x i * v.val x k + v.val x i * β x k) := by
    intro x
    simp only [pairC, Fin.sum_univ_two]
    conv_rhs => rw [← Complex.re_add_im (β x 0), ← Complex.re_add_im (β x 1)]
    ring
  have hint : ∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i z.val x k) *
        (β x i * v.val x k + v.val x i * β x k) ∂dx =
      (∫ x, pairC z.val v.val (fun x k => ((β x k).re : ℂ)) x ∂dx) +
        Complex.I * ∫ x, pairC z.val v.val (fun x k => ((β x k).im : ℂ)) x ∂dx := by
    rw [← integral_const_mul, ← integral_add iR (iI.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => (hpt x).symm)
  unfold transOpCAE
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right,
    key _ hre, key _ him, hint]
  ring

/-! ## Bounds -/

lemma measurable_nucSq {β : Point → Idx → ℂ} (hβ : Measurable β) : Measurable fun x => nucSq (β x) := by
  have h0 : Measurable fun x => β x 0 := (measurable_pi_apply 0).comp hβ
  have h1 : Measurable fun x => β x 1 := (measurable_pi_apply 1).comp hβ
  unfold nucSq
  exact ((h0.norm.pow_const 2).add (h1.norm.pow_const 2)).add (measurable_const.mul
    (((Complex.measurable_re.comp h0).mul (Complex.measurable_im.comp h1)).sub
      ((Complex.measurable_re.comp h1).mul (Complex.measurable_im.comp h0))).abs)

lemma nucSq_le_of_ae {β : Point → Idx → ℂ} {B : ℝ} {x : Point} (hx : ∀ k, ‖β x k‖ ≤ B) :
    nucSq (β x) ≤ 4 * B ^ 2 := by
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (hx 0) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hx 1) 2
  have := nucSq_le_two (β x)
  linarith

/-- The pointwise integrand √2|sym∇z| · N(β)|v| of the both-trial bound. -/
def bothC (z v : Field ℂ) (β : Point → Idx → ℂ) (x : Point) : ℝ :=
  (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD z x i k‖ ^ 2)) *
    (Real.sqrt (nucSq (β x)) * Real.sqrt (‖v x 0‖ ^ 2 + ‖v x 1‖ ^ 2))

lemma bothC_nonneg (z v : Field ℂ) (β : Point → Idx → ℂ) (x : Point) : 0 ≤ bothC z v β x := by
  unfold bothC; positivity

lemma symSq_le {z : Field ℂ} {C : ℝ} (hC : ∀ i k x, ‖partialD i z x k‖ ≤ C) (x : Point) :
    ∑ i : Idx, ∑ k : Idx, ‖symD z x i k‖ ^ 2 ≤ 4 * C ^ 2 := by
  have hsd : ∀ i k, ‖symD z x i k‖ ≤ C := fun i k => by
    unfold symD
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le (partialD i z x k) (partialD k z x i)
    linarith [hC i k x, hC k i x]
  simp only [Fin.sum_univ_two]
  have h0 := fun i k => pow_le_pow_left₀ (norm_nonneg _) (hsd i k) 2
  linarith [h0 0 0, h0 0 1, h0 1 0, h0 1 1]

lemma measurable_symSq (z : Field ℂ) :
    Measurable fun x => ∑ i : Idx, ∑ k : Idx, ‖symD z x i k‖ ^ 2 :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    (measurable_symD z i k).norm.pow_const 2

lemma measurable_velSq {v : Field ℂ} (hv : Continuous v) :
    Measurable fun x => ‖v x 0‖ ^ 2 + ‖v x 1‖ ^ 2 :=
  ((((continuous_apply 0).comp hv).norm.pow 2).add (((continuous_apply 1).comp hv).norm.pow 2)).measurable

lemma integrable_bothC {z v : Field ℂ} (hz : LipSol z) (hv : LipSol v) {β : Point → Idx → ℂ}
    (hβ : Measurable β) {B : ℝ} (hB : ∀ᵐ x ∂dx, ∀ k, ‖β x k‖ ≤ B) : Integrable (bothC z v β) dx := by
  obtain ⟨C, hC⟩ := hz.bound_partialD
  obtain ⟨CU, hCU⟩ := hv.bound
  have hm : Measurable (bothC z v β) := by
    unfold bothC
    exact (measurable_const.mul (measurable_symSq z).sqrt).mul
      ((measurable_nucSq hβ).sqrt.mul (measurable_velSq hv.continuous).sqrt)
  refine integrable_dx_of_ae_bound hm.aestronglyMeasurable (C := Real.sqrt 2 * Real.sqrt (4 * C ^ 2) *
      (Real.sqrt (4 * B ^ 2) * Real.sqrt (2 * CU ^ 2))) ?_ hv.2.1 (fun x hx => ?_)
  · filter_upwards [hB] with x hx
    rw [Real.norm_of_nonneg (bothC_nonneg _ _ _ _)]
    unfold bothC
    have hS := symSq_le hC x
    have hN := nucSq_le_of_ae hx
    have hu2 : ∀ k, ‖v x k‖ ^ 2 ≤ CU ^ 2 := fun k => pow_le_pow_left₀ (norm_nonneg _) (hCU k x) 2
    have hV : ‖v x 0‖ ^ 2 + ‖v x 1‖ ^ 2 ≤ 2 * CU ^ 2 := by linarith [hu2 0, hu2 1]
    gcongr
  · have h0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [bothC, h0]

/-- ∫ N(β)²|v|² is finite. -/
lemma integrable_nucV {β : Point → Idx → ℂ} (hβ : EssBC β) (v : TestSol (rotKappa 1)) :
    Integrable (fun x => nucSq (β x) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2)) dx := by
  obtain ⟨hm, B, hB⟩ := hβ
  obtain ⟨CU, hCU⟩ := v.lip.bound
  refine integrable_dx_of_ae_bound ((measurable_nucSq hm).mul
    (measurable_velSq v.lip.continuous)).aestronglyMeasurable (C := 4 * B ^ 2 * (2 * CU ^ 2)) ?_
    v.lip.2.1 (fun x hx => ?_)
  · filter_upwards [hB] with x hx
    have hN := nucSq_le_of_ae hx
    have hu2 : ∀ k, ‖v.val x k‖ ^ 2 ≤ CU ^ 2 := fun k => pow_le_pow_left₀ (norm_nonneg _) (hCU k x) 2
    rw [Real.norm_of_nonneg (mul_nonneg (nucSq_nonneg _) (by positivity))]
    exact mul_le_mul hN (by linarith [hu2 0, hu2 1]) (by positivity) (by positivity)
  · have h0 : v.val x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

/-- ∫ 2|sym∇z|² N(β)² is finite. -/
lemma integrable_strainNuc {β : Point → Idx → ℂ} (hβ : EssBC β) (z : TestSol (rotKappa 1)) :
    Integrable (fun x => 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) * nucSq (β x)) dx := by
  obtain ⟨hm, B, hB⟩ := hβ
  obtain ⟨C, hC⟩ := z.lip.bound_partialD
  refine integrable_dx_of_ae_bound (((measurable_const.mul (measurable_symSq z.val)).mul
    (measurable_nucSq hm))).aestronglyMeasurable (C := 2 * (4 * C ^ 2) * (4 * B ^ 2)) ?_
    z.lip.2.1 (fun x hx => ?_)
  · filter_upwards [hB] with x hx
    have hN := nucSq_le_of_ae hx
    have hS := symSq_le hC x
    have hS0 : 0 ≤ ∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hS0) (nucSq_nonneg _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hN (nucSq_nonneg _) (by positivity)
  · have h0 : ∀ i, partialD i z.val x = 0 := (vanish hx).2
    simp [symD, h0]

/-- **Both arguments trial fields**: ‖⟨z, 𝒯_ℂ(β) v⟩‖ ≤ ∫ √2|sym∇z| N(β) |v| dx. -/
theorem transOpC_both_le {β : Point → Idx → ℂ} (hβ : EssBC β) (z v : TestSol (rotKappa 1)) :
    ‖inner ℂ (toVκ (rotKappa 1) z) (transOpCAE β (toVκ (rotKappa 1) v))‖ ≤
      ∫ x, bothC z.val v.val β x ∂dx := by
  rw [inner_transOpCAE_toVκ hβ, norm_neg]
  obtain ⟨hm, B, hB⟩ := hβ
  refine norm_integral_le_of_norm_le (integrable_bothC z.lip v.lip hm hB) ?_
  filter_upwards [z.lip.2.2.2] with x hdiv
  exact pair_ptC z.val v.val β x hdiv

/-- ∫_Ω 2|sym∇z|² ≤ ‖z‖² on trial fields. -/
lemma two_symSq_le (z : TestSol (rotKappa 1)) :
    ∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) ∂dx ≤ ‖z‖ ^ 2 := by
  rw [integral_const_mul, sym_half_re z.lip]
  have := grad_sq_le (rotKappa 1) z
  linarith

/-- **Complex transport pairing on trial fields, against N(β)|v|.**
‖⟨z, 𝒯_ℂ(β) v⟩‖ ≤ ‖z‖ · (∫ N(β)²|v|²)^{1/2}. -/
theorem transOpC_test_le {β : Point → Idx → ℂ} (hβ : EssBC β) (v z : TestSol (rotKappa 1)) :
    ‖inner ℂ (toVκ (rotKappa 1) z) (transOpCAE β (toVκ (rotKappa 1) v))‖ ≤
      ‖z‖ * Real.sqrt (∫ x, nucSq (β x) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ∂dx) := by
  refine (transOpC_both_le hβ z v).trans ?_
  have hQI := integrable_nucV hβ v
  obtain ⟨hm, B, hB⟩ := hβ
  let p := fun x => Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2)
  let q := fun x => Real.sqrt (nucSq (β x)) * Real.sqrt (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2)
  have hp2 : ∀ x, p x ^ 2 = 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) := fun x => by
    simp only [p, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _ :
        (0:ℝ) ≤ ∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2)]
  have hq2 : ∀ x, q x ^ 2 = nucSq (β x) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) := fun x => by
    simp only [q, mul_pow, Real.sq_sqrt (nucSq_nonneg _),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hpm : AEStronglyMeasurable p dx :=
    ((measurable_symSq z.val).sqrt.const_mul _).aestronglyMeasurable
  have hqm : AEStronglyMeasurable q dx :=
    ((measurable_nucSq hm).sqrt.mul (measurable_velSq v.lip.continuous).sqrt).aestronglyMeasurable
  have hp : MemLp p 2 dx := (memLp_two_iff_integrable_sq hpm).2
    ((((integrable_symSq z.lip).const_mul 2).restrict (s := Ω)).congr
      (ae_of_all _ fun x => (hp2 x).symm))
  have hq : MemLp q 2 dx := (memLp_two_iff_integrable_sq hqm).2
    (hQI.congr (ae_of_all _ fun x => (hq2 x).symm))
  have hp' : ∫ x, p x ^ 2 ∂dx ≤ ‖z‖ ^ 2 := by
    simp_rw [hp2]; exact two_symSq_le z
  have hh : ∀ᵐ x ∂dx, |bothC z.val v.val β x| ≤ ‖p x‖ * ‖q x‖ := Eventually.of_forall fun x => by
    rw [abs_of_nonneg (bothC_nonneg _ _ _ _), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact le_rfl
  have hc := cell_product dx (bothC z.val v.val β) p q ‖z‖ (norm_nonneg _) hp hq hp' hh
  simp_rw [hq2] at hc
  exact (le_abs_self _).trans hc

/-- The same with any z ∈ V_κ (density in z). -/
theorem transOpC_trial_le {β : Point → Idx → ℂ} (hβ : EssBC β) (v : TestSol (rotKappa 1))
    (y : Vκ (rotKappa 1)) :
    ‖inner ℂ y (transOpCAE β (toVκ (rotKappa 1) v))‖ ≤
      ‖y‖ * Real.sqrt (∫ x, nucSq (β x) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ∂dx) := by
  set c := Real.sqrt (∫ x, nucSq (β x) * (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ∂dx)
  have hcl : IsClosed {w : UniformSpace.Completion (TestSol (rotKappa 1)) |
      ‖inner ℂ (w : Vκ (rotKappa 1)) (transOpCAE β (toVκ (rotKappa 1) v))‖ ≤ ‖(w : Vκ (rotKappa 1))‖ * c} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_norm.mul continuous_const)
  refine UniformSpace.Completion.induction_on (p := fun w : UniformSpace.Completion (TestSol (rotKappa 1)) =>
    ‖inner ℂ (w : Vκ (rotKappa 1)) (transOpCAE β (toVκ (rotKappa 1) v))‖ ≤ ‖(w : Vκ (rotKappa 1))‖ * c)
    y hcl fun w => ?_
  change ‖inner ℂ (toVκ (rotKappa 1) w) (transOpCAE β (toVκ (rotKappa 1) v))‖ ≤ ‖toVκ (rotKappa 1) w‖ * c
  rw [norm_toVκ]
  exact transOpC_test_le hβ v w

/-- **Fixed trial field on the left, against the mass norm.**
‖⟨z, 𝒯_ℂ(β) v⟩‖ ≤ (∫ 2|sym∇z|² N(β)²)^{1/2} · ‖ι v‖ for trial v. -/
theorem transOpC_test_left_le {β : Point → Idx → ℂ} (hβ : EssBC β) (v z : TestSol (rotKappa 1)) :
    ‖inner ℂ (toVκ (rotKappa 1) z) (transOpCAE β (toVκ (rotKappa 1) v))‖ ≤
      Real.sqrt (∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) * nucSq (β x) ∂dx) *
        ‖ι (rotKappa 1) (toVκ (rotKappa 1) v)‖ := by
  refine (transOpC_both_le hβ z v).trans ?_
  have hPI := integrable_strainNuc hβ z
  obtain ⟨hm, B, hB⟩ := hβ
  let p := fun x => Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) *
    Real.sqrt (nucSq (β x))
  let q := fun x => Real.sqrt (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2)
  have hS0 : ∀ x, (0:ℝ) ≤ ∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2 := fun x =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp2 : ∀ x, p x ^ 2 = 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) * nucSq (β x) := fun x => by
    simp only [p, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (hS0 x),
      Real.sq_sqrt (nucSq_nonneg _)]
  have hq2 : ∀ x, q x ^ 2 = ‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2 := fun x =>
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hpm : AEStronglyMeasurable p dx :=
    (((measurable_symSq z.val).sqrt.const_mul _).mul (measurable_nucSq hm).sqrt).aestronglyMeasurable
  have hqm : AEStronglyMeasurable q dx := (measurable_velSq v.lip.continuous).sqrt.aestronglyMeasurable
  have hQ2I : Integrable (fun x => ‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) dx := by
    refine (L4.integrable_sum_sq v.lip).restrict.congr (ae_of_all _ fun x => ?_)
    simp only [Fin.sum_univ_two]
  have hp : MemLp p 2 dx := (memLp_two_iff_integrable_sq hpm).2
    (hPI.congr (ae_of_all _ fun x => (hp2 x).symm))
  have hq : MemLp q 2 dx := (memLp_two_iff_integrable_sq hqm).2
    (hQ2I.congr (ae_of_all _ fun x => (hq2 x).symm))
  have hI0 : 0 ≤ ∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) * nucSq (β x) ∂dx :=
    integral_nonneg fun x => mul_nonneg (mul_nonneg (by norm_num) (hS0 x)) (nucSq_nonneg _)
  have hp' : ∫ x, p x ^ 2 ∂dx ≤
      Real.sqrt (∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) * nucSq (β x) ∂dx) ^ 2 := by
    rw [Real.sq_sqrt hI0]
    simp_rw [hp2]
    exact le_rfl
  have hh : ∀ᵐ x ∂dx, |bothC z.val v.val β x| ≤ ‖p x‖ * ‖q x‖ := Eventually.of_forall fun x => by
    rw [abs_of_nonneg (bothC_nonneg _ _ _ _), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    simp only [bothC, p, q]
    exact le_of_eq (by ring)
  have hc := cell_product dx (bothC z.val v.val β) p q _ (Real.sqrt_nonneg _) hp hq hp' hh
  simp_rw [hq2] at hc
  have hn : Real.sqrt (∫ x, (‖v.val x 0‖ ^ 2 + ‖v.val x 1‖ ^ 2) ∂dx) =
      ‖ι (rotKappa 1) (toVκ (rotKappa 1) v)‖ := by
    rw [ι_toVκ, ι₀_apply, ← Real.sqrt_sq (norm_nonneg (ι₀ₗ (rotKappa 1) v)), norm_ι₀ₗ_sq]
    simp only [Fin.sum_univ_two]
  rw [hn] at hc
  exact (le_abs_self _).trans hc

/-- The same with any v ∈ V_κ (density in v). -/
theorem transOpC_trial_left_le {β : Point → Idx → ℂ} (hβ : EssBC β) (z : TestSol (rotKappa 1))
    (y : Vκ (rotKappa 1)) :
    ‖inner ℂ (toVκ (rotKappa 1) z) (transOpCAE β y)‖ ≤
      Real.sqrt (∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) * nucSq (β x) ∂dx) *
        ‖ι (rotKappa 1) y‖ := by
  set c := Real.sqrt (∫ x, 2 * (∑ i : Idx, ∑ k : Idx, ‖symD z.val x i k‖ ^ 2) * nucSq (β x) ∂dx)
  have hcl : IsClosed {w : UniformSpace.Completion (TestSol (rotKappa 1)) |
      ‖inner ℂ (toVκ (rotKappa 1) z) (transOpCAE β (w : Vκ (rotKappa 1)))‖ ≤
        c * ‖ι (rotKappa 1) (w : Vκ (rotKappa 1))‖} :=
    isClosed_le (continuous_const.inner (transOpCAE β).continuous).norm
      (continuous_const.mul (ι (rotKappa 1)).continuous.norm)
  refine UniformSpace.Completion.induction_on (p := fun w : UniformSpace.Completion (TestSol (rotKappa 1)) =>
    ‖inner ℂ (toVκ (rotKappa 1) z) (transOpCAE β (w : Vκ (rotKappa 1)))‖ ≤
      c * ‖ι (rotKappa 1) (w : Vκ (rotKappa 1))‖) y hcl fun u => ?_
  change ‖inner ℂ (toVκ (rotKappa 1) z) (transOpCAE β (toVκ (rotKappa 1) u))‖ ≤
    c * ‖ι (rotKappa 1) (toVκ (rotKappa 1) u)‖
  exact transOpC_test_left_le hβ u z

end Sym
end Karman.Wake.Move

#print axioms Karman.Wake.Move.tfMC_sq_eq
#print axioms Karman.Wake.Move.pair_sq_leC
#print axioms Karman.Wake.Move.nucSq_le_two
#print axioms Karman.Wake.Move.tfMC_sq_not_eucl
#print axioms Karman.Wake.Move.Sym.inner_transOpCAE_toVκ
#print axioms Karman.Wake.Move.Sym.transOpC_both_le
#print axioms Karman.Wake.Move.Sym.transOpC_test_le
#print axioms Karman.Wake.Move.Sym.transOpC_trial_le
#print axioms Karman.Wake.Move.Sym.transOpC_test_left_le
#print axioms Karman.Wake.Move.Sym.transOpC_trial_left_le
