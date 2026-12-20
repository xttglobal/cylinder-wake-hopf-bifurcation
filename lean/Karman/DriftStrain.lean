import Karman.TransportMap
import Karman.HQOrthIBP

/-! # Drift and strain: the first step of the rotated lower form of the centre operator

paper.tex §14.1: "Re[(1−iδ)⟨Av,v⟩] ≥ (1−η)‖∇v‖² + ∫(m|v|² + λ_c E_b v·v̄). Indeed drift is skew, so
costs at most δλ_c|U_b||∇v||v| before Young's inequality. The antisymmetric part of the other term costs
the curl term in m." Here it is proved for a generic transport field `b` (measurable, bounded by `B`,
Lipschitz, divergence zero a.e. on Ω), for every `w ∈ V_κ`:

  −η‖γ w‖² + ∫_Ω q(x, (ι w)(x)) dx ≤ Re[(1 − iδ)·c·⟨w, 𝒯(b) w⟩]          (`drift_strain_lower`)

with E = (∂b + ∂bᵀ)/2 (`strain`), curl b = ∂₀b₁ − ∂₁b₀ (`curlB`) and
  q(x, w) = c·Re(w̄ᵀ E w) − δ²c²/(4η)·|b|²|w|² − (δc/2)·|curl b|·|w|²                 (`q`).

Route. On trial fields (`trial_le`): ⟨u, 𝒯u⟩ = −X − Y with X = ∫ Σ conj(∂ᵢu_k) bᵢu_k and
Y = ∫ Σ conj(∂ᵢu_k) uᵢb_k. Integration by parts (`HQ.ibp_zero`) with div b = 0 gives
X + conj X = 0 (`ibp_x`), and with div u = 0 gives Y = −∫ Σ conj(u_k)(∂ᵢb_k)uᵢ (`ibp_y`). The pointwise
inequality `pt_ineq` (strain part exact, antisymmetric part bounded by |curl b|/2·|u|², drift part by
Young per entry) integrates to the claim. Density: ∫ q(x, f x) = Re⟪f, M f⟫ for the bounded
multiplication operator `qOp` on L²(Ω; ℂ²) (`integral_q_eq`), so both sides are continuous on V_κ.
Corollary `grad_mass_rot`: Re[(1−iδ)(⟨w, 𝒢w⟩ + iω⟨w, 𝒩w⟩)] = ‖γ w‖² + δω‖ι w‖².
-/

noncomputable section
namespace Karman.Wake
namespace VK
namespace DriftStrain
open MeasureTheory UniformSpace
open scoped ComplexConjugate NNReal

/-! ## 1. Pointwise algebra -/

lemma young {η : ℝ} (hη : 0 < η) (β d : ℝ) : β * d ≤ η * d ^ 2 + β ^ 2 / (4 * η) := by
  have h4 : (4 * η) ≠ 0 := by positivity
  have h : η * d ^ 2 + β ^ 2 / (4 * η) - β * d = (2 * η * d - β) ^ 2 / (4 * η) := by
    field_simp
    ring
  have : 0 ≤ (2 * η * d - β) ^ 2 / (4 * η) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma re_rot (c δ : ℝ) (z : ℂ) :
    ((1 - (δ : ℂ) * Complex.I) * ((c : ℂ) * z)).re = c * z.re + δ * c * z.im := by
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.mul_im, Complex.sub_im,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma strain_re (u : Idx → ℂ) (G : Idx → Idx → ℝ) :
    (∑ k : Idx, ∑ i : Idx, conj (u k) * ((((G k i + G i k) / 2 : ℝ)) * u i)).re =
      (∑ k : Idx, ∑ i : Idx, conj (u k) * ((G k i : ℂ) * u i)).re := by
  simp only [Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

lemma tp_im (u : Idx → ℂ) (G : Idx → Idx → ℝ) :
    (∑ k : Idx, ∑ i : Idx, conj (u k) * ((G k i : ℂ) * u i)).im =
      (G 0 1 - G 1 0) * ((u 0).re * (u 1).im - (u 0).im * (u 1).re) := by
  simp only [Fin.sum_univ_two, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

lemma cross_le (u : Idx → ℂ) :
    |(u 0).re * (u 1).im - (u 0).im * (u 1).re| ≤ (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) / 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, abs_le]
  constructor
  · nlinarith [sq_nonneg ((u 0).re + (u 1).im), sq_nonneg ((u 0).im - (u 1).re)]
  · nlinarith [sq_nonneg ((u 0).re - (u 1).im), sq_nonneg ((u 0).im + (u 1).re)]

lemma xp_norm_le (u : Idx → ℂ) (D : Idx → Idx → ℂ) (bb : Idx → ℝ) :
    ‖∑ i : Idx, ∑ k : Idx, conj (D i k) * ((bb i : ℂ) * u k)‖ ≤
      ∑ i : Idx, ∑ k : Idx, ‖D i k‖ * (|bb i| * ‖u k‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)))
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]

lemma xp_young {c δ η : ℝ} (hη : 0 < η) (u : Idx → ℂ) (D : Idx → Idx → ℂ) (bb : Idx → ℝ) :
    δ * c * ∑ i : Idx, ∑ k : Idx, ‖D i k‖ * (|bb i| * ‖u k‖) ≤
      η * ∑ i : Idx, ∑ k : Idx, ‖D i k‖ ^ 2 +
        δ ^ 2 * c ^ 2 / (4 * η) * (bb 0 ^ 2 + bb 1 ^ 2) * (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) := by
  have e : ∀ i k, (δ * c * (|bb i| * ‖u k‖)) ^ 2 / (4 * η) =
      δ ^ 2 * c ^ 2 / (4 * η) * (bb i ^ 2 * ‖u k‖ ^ 2) := by
    intro i k
    rw [mul_pow, mul_pow, mul_pow, sq_abs]
    ring
  have hy : ∀ i k, δ * c * (|bb i| * ‖u k‖) * ‖D i k‖ ≤
      η * ‖D i k‖ ^ 2 + δ ^ 2 * c ^ 2 / (4 * η) * (bb i ^ 2 * ‖u k‖ ^ 2) := by
    intro i k
    rw [← e]
    exact young hη _ _
  have h00 := hy 0 0
  have h01 := hy 0 1
  have h10 := hy 1 0
  have h11 := hy 1 1
  simp only [Fin.sum_univ_two]
  linarith

/-- **The pointwise inequality.** `u` the value of the field, `D i k = ∂ᵢu_k`, `bb` the value of `b`,
`G k i = ∂ᵢb_k`. -/
theorem pt_ineq {c δ η : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 < η) (u : Idx → ℂ)
    (D : Idx → Idx → ℂ) (bb : Idx → ℝ) (G : Idx → Idx → ℝ) :
    c * (∑ k : Idx, ∑ i : Idx, conj (u k) * ((((G k i + G i k) / 2 : ℝ)) * u i)).re
      - δ ^ 2 * c ^ 2 / (4 * η) * (bb 0 ^ 2 + bb 1 ^ 2) * (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2)
      - δ * c / 2 * |G 1 0 - G 0 1| * (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2)
      - η * ∑ i : Idx, ∑ k : Idx, ‖D i k‖ ^ 2 ≤
    -(δ * c) * (∑ i : Idx, ∑ k : Idx, conj (D i k) * ((bb i : ℂ) * u k)).im
      + c * (∑ k : Idx, ∑ i : Idx, conj (u k) * ((G k i : ℂ) * u i)).re
      + δ * c * (∑ k : Idx, ∑ i : Idx, conj (u k) * ((G k i : ℂ) * u i)).im := by
  rw [strain_re, tp_im]
  have hdc : 0 ≤ δ * c := mul_nonneg hδ hc
  set X := ∑ i : Idx, ∑ k : Idx, conj (D i k) * ((bb i : ℂ) * u k) with hX
  have h1 : δ * c * X.im ≤ δ * c * ‖X‖ :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm X)) hdc
  have h2 : δ * c * ‖X‖ ≤ δ * c * ∑ i : Idx, ∑ k : Idx, ‖D i k‖ * (|bb i| * ‖u k‖) :=
    mul_le_mul_of_nonneg_left (xp_norm_le u D bb) hdc
  have h3 := xp_young (c := c) (δ := δ) hη u D bb
  set a := (u 0).re * (u 1).im - (u 0).im * (u 1).re with ha
  have h4 : -(|G 1 0 - G 0 1| * ((‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) / 2)) ≤ (G 0 1 - G 1 0) * a := by
    have e1 := neg_abs_le ((G 0 1 - G 1 0) * a)
    have e2 : |(G 0 1 - G 1 0) * a| ≤ |G 1 0 - G 0 1| * ((‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) / 2) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (cross_le u) (abs_nonneg _)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hdc
  nlinarith [h1, h2, h3, h5]

/-! ## 2. Strain, curl, the density q and its matrix -/

variable (b : Point → Idx → ℝ)

/-- The strain E_{ki} = (∂ᵢb_k + ∂_k bᵢ)/2, from the a.e. partials. -/
def strain (x : Point) (k i : Idx) : ℝ := (partialD i b x k + partialD k b x i) / 2

/-- curl b = ∂₀b₁ − ∂₁b₀. -/
def curlB (x : Point) : ℝ := partialD 0 b x 1 - partialD 1 b x 0

/-- The density q(x, w) = c·Re(w̄ᵀEw) − δ²c²/(4η)·|b|²|w|² − (δc/2)·|curl b|·|w|². -/
def q (c δ η : ℝ) (x : Point) (w : EuclideanSpace ℂ Idx) : ℝ :=
  c * (∑ k : Idx, ∑ i : Idx, conj (w k) * ((strain b x k i : ℂ) * w i)).re
    - δ ^ 2 * c ^ 2 / (4 * η) * (b x 0 ^ 2 + b x 1 ^ 2) * ‖w‖ ^ 2
    - δ * c / 2 * |curlB b x| * ‖w‖ ^ 2

/-- The scalar part of q. -/
def sc (c δ η : ℝ) (x : Point) : ℝ :=
  δ ^ 2 * c ^ 2 / (4 * η) * (b x 0 ^ 2 + b x 1 ^ 2) + δ * c / 2 * |curlB b x|

/-- The real matrix field of q: c·E − sc·Id. -/
def mat (c δ η : ℝ) (x : Point) (k i : Idx) : ℝ :=
  c * strain b x k i - sc b c δ η x * (if k = i then 1 else 0)

/-- Multiplication by a real matrix field. -/
def mulVec (m : Point → Idx → Idx → ℝ) (x : Point) (v : EuclideanSpace ℂ Idx) :
    EuclideanSpace ℂ Idx :=
  WithLp.toLp 2 (fun k => ∑ i : Idx, (m x k i : ℂ) * v i)

@[simp] lemma mulVec_apply (m : Point → Idx → Idx → ℝ) (x : Point) (v : EuclideanSpace ℂ Idx)
    (k : Idx) : mulVec m x v k = ∑ i : Idx, (m x k i : ℂ) * v i := rfl

lemma q_eq (c δ η : ℝ) (x : Point) (w : EuclideanSpace ℂ Idx) :
    q b c δ η x w = (inner ℂ w (mulVec (mat b c δ η) x w)).re := by
  rw [PiLp.inner_apply, q, EuclideanSpace.norm_sq_eq]
  simp only [mulVec_apply, mat, sc, RCLike.inner_apply', Fin.sum_univ_two, Fin.isValue,
    if_true, Complex.ofReal_sub, Complex.ofReal_mul]
  simp only [show ((0 : Idx) = 1) = False from by decide, show ((1 : Idx) = 0) = False from by decide,
    if_false]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.sub_im, Complex.add_im,
    Complex.sq_norm, Complex.normSq_apply, mul_one, mul_zero]
  ring

lemma meas_pd (i k : Idx) : Measurable fun x => partialD i b x k :=
  (measurable_pi_apply k).comp (measurable_fderiv_apply_const ℝ b (axis i))

lemma abs_partialD_le {Kb : ℝ≥0} (hKb : LipschitzWith Kb b) (i k : Idx) (x : Point) :
    |partialD i b x k| ≤ Kb := by
  have h1 : ‖partialD i b x k‖ ≤ ‖partialD i b x‖ := norm_le_pi_norm _ k
  have h2 : ‖partialD i b x‖ ≤ ‖fderiv ℝ b x‖ * ‖axis i‖ := (fderiv ℝ b x).le_opNorm _
  have h3 := norm_fderiv_le_of_lipschitz ℝ hKb (x₀ := x)
  have h4 := HQ.norm_axis_le i
  rw [← Real.norm_eq_abs]
  calc _ ≤ ‖fderiv ℝ b x‖ * ‖axis i‖ := h1.trans h2
    _ ≤ Kb * 1 := mul_le_mul h3 h4 (norm_nonneg _) Kb.2
    _ = Kb := mul_one _

lemma meas_mat (hb : Measurable b) (c δ η : ℝ) (k i : Idx) :
    Measurable fun x => mat b c δ η x k i := by
  have hbj : ∀ j, Measurable fun x => b x j := fun j => (measurable_pi_apply j).comp hb
  have hs : Measurable fun x => strain b x k i := ((meas_pd b i k).add (meas_pd b k i)).div_const 2
  have hcu : Measurable fun x => |curlB b x| :=
    continuous_abs.measurable.comp ((meas_pd b 0 1).sub (meas_pd b 1 0))
  have hsc : Measurable fun x => sc b c δ η x :=
    ((((hbj 0).pow_const 2).add ((hbj 1).pow_const 2)).const_mul _).add (hcu.const_mul _)
  exact (hs.const_mul c).sub (hsc.mul_const _)

/-- The bound of the matrix field. -/
def cM (Kb : ℝ≥0) (B c δ η : ℝ) : ℝ := c * Kb + (δ ^ 2 * c ^ 2 / (4 * η) * (2 * B ^ 2) + δ * c * Kb)

lemma abs_mat_le {Kb : ℝ≥0} (hKb : LipschitzWith Kb b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B)
    {c δ η : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 < η) (x : Point) (k i : Idx) :
    |mat b c δ η x k i| ≤ cM Kb B c δ η := by
  have hE : |strain b x k i| ≤ Kb := by
    unfold strain
    rw [abs_div, abs_two]
    have := abs_add_le (partialD i b x k) (partialD k b x i)
    have := abs_partialD_le b hKb i k x
    have := abs_partialD_le b hKb k i x
    linarith
  have hcu : |curlB b x| ≤ 2 * Kb := by
    unfold curlB
    have := abs_sub (partialD 0 b x 1) (partialD 1 b x 0)
    have := abs_partialD_le b hKb 0 1 x
    have := abs_partialD_le b hKb 1 0 x
    linarith
  have hb2 : ∀ j, b x j ^ 2 ≤ B ^ 2 := fun j => by
    have h := hB x j
    have h0 := abs_nonneg (b x j)
    rw [← sq_abs]
    nlinarith
  have hK : 0 ≤ δ ^ 2 * c ^ 2 / (4 * η) := div_nonneg (by positivity) (by linarith)
  have hdc : 0 ≤ δ * c / 2 := by have := mul_nonneg hδ hc; linarith
  have hsc0 : 0 ≤ sc b c δ η x :=
    add_nonneg (mul_nonneg hK (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg hdc (abs_nonneg _))
  have hsc1 : sc b c δ η x ≤ δ ^ 2 * c ^ 2 / (4 * η) * (2 * B ^ 2) + δ * c * Kb := by
    unfold sc
    have e1 : δ ^ 2 * c ^ 2 / (4 * η) * (b x 0 ^ 2 + b x 1 ^ 2) ≤
        δ ^ 2 * c ^ 2 / (4 * η) * (2 * B ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hb2 0, hb2 1]) hK
    have e2 : δ * c / 2 * |curlB b x| ≤ δ * c / 2 * (2 * Kb) := mul_le_mul_of_nonneg_left hcu hdc
    linarith
  have hcE : |c * strain b x k i| ≤ c * Kb := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hE hc
  have hd : |sc b c δ η x * (if k = i then (1 : ℝ) else 0)| ≤ sc b c δ η x := by
    split_ifs
    · rw [mul_one, abs_of_nonneg hsc0]
    · rw [mul_zero, abs_zero]; exact hsc0
  unfold mat cM
  calc _ ≤ |c * strain b x k i| + |sc b c δ η x * (if k = i then (1 : ℝ) else 0)| := abs_sub _ _
    _ ≤ _ := by linarith

/-! ## 3. The multiplication operator on L²(Ω; ℂ²) -/

section Op
variable (m : Point → Idx → Idx → ℝ) (hm : ∀ k i, Measurable fun x => m x k i) (C : ℝ)
  (hC : ∀ x k i, |m x k i| ≤ C)

include hC in
lemma norm_mulVec_le (x : Point) (v : EuclideanSpace ℂ Idx) : ‖mulVec m x v‖ ≤ 4 * C * ‖v‖ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x 0 0)
  have hterm : ∀ k i, ‖(m x k i : ℂ) * v i‖ ≤ C * ‖v‖ := fun k i => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hC x k i) (PiLp.norm_apply_le v i) (norm_nonneg _) hC0
  have hcomp : ∀ k, ‖mulVec m x v k‖ ≤ 2 * C * ‖v‖ := by
    intro k
    rw [mulVec_apply, Fin.sum_univ_two]
    have h0 := hterm k 0
    have h1 := hterm k 1
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 2 * C * ‖v‖ := by linarith
  have hsq : ‖mulVec m x v‖ ^ 2 ≤ (4 * C * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have a0 := pow_le_pow_left₀ (norm_nonneg _) (hcomp 0) 2
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (hcomp 1) 2
    nlinarith [sq_nonneg (C * ‖v‖)]
  have hr : 0 ≤ 4 * C * ‖v‖ := mul_nonneg (by linarith) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero).1 hsq

include hm in
lemma meas_mulF (f : Mass) : Measurable fun x => mulVec m x (f x) := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Idx => ℂ)).measurable.comp
    (measurable_pi_lambda _ fun k => ?_)
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Complex.measurable_ofReal.comp (hm k i)).mul
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Idx => ℂ) i).measurable.comp
      (Lp.stronglyMeasurable f).measurable)

include hm hC in
lemma memLp_mulF (f : Mass) : MemLp (fun x => mulVec m x (f x)) 2 dx :=
  (Lp.memLp f).of_le_mul (meas_mulF m hm f).aestronglyMeasurable
    (ae_of_all _ fun x => norm_mulVec_le m C hC x (f x))

/-- Multiplication by `m`, as a linear map of `Mass`. -/
def mulOpL : Mass →ₗ[ℂ] Mass where
  toFun f := (memLp_mulF m hm C hC f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx]
    ext k
    simp only [mulVec_apply, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul a f] with x hx
    rw [hx]
    ext k
    simp only [mulVec_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma mulOpL_apply (f : Mass) : mulOpL m hm C hC f = (memLp_mulF m hm C hC f).toLp _ := rfl

lemma norm_mulOpL_le (f : Mass) : ‖mulOpL m hm C hC f‖ ≤ 4 * C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  rw [mulOpL_apply]
  filter_upwards [MemLp.coeFn_toLp (memLp_mulF m hm C hC f)] with x hx
  rw [hx]
  exact norm_mulVec_le m C hC x (f x)

/-- Multiplication by `m`, bounded by `4C`. -/
def mulOp : Mass →L[ℂ] Mass := (mulOpL m hm C hC).mkContinuous (4 * C) (norm_mulOpL_le m hm C hC)

lemma coeFn_mulOp (f : Mass) :
    (mulOp m hm C hC f : Point → EuclideanSpace ℂ Idx) =ᵐ[dx] fun x => mulVec m x (f x) := by
  change ((mulOpL m hm C hC f : Mass) : Point → EuclideanSpace ℂ Idx) =ᵐ[dx] _
  rw [mulOpL_apply]
  exact MemLp.coeFn_toLp (memLp_mulF m hm C hC f)

end Op

/-- The operator of the density q on `Mass`. -/
def qOp (hb : Measurable b) {Kb : ℝ≥0} (hKb : LipschitzWith Kb b) {B : ℝ}
    (hB : ∀ x k, |b x k| ≤ B) {c δ η : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 < η) : Mass →L[ℂ] Mass :=
  mulOp (mat b c δ η) (meas_mat b hb c δ η) (cM Kb B c δ η) (abs_mat_le b hKb hB hc hδ hη)

section QOp
variable (hb : Measurable b) {Kb : ℝ≥0} (hKb : LipschitzWith Kb b) {B : ℝ}
  (hB : ∀ x k, |b x k| ≤ B) {c δ η : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 < η)

lemma q_ae (f : Mass) : ∀ᵐ x ∂dx,
    RCLike.re (inner ℂ (f x) ((qOp b hb hKb hB hc hδ hη f : Mass) x)) = q b c δ η x (f x) := by
  filter_upwards [coeFn_mulOp (mat b c δ η) (meas_mat b hb c δ η) (cM Kb B c δ η)
    (abs_mat_le b hKb hB hc hδ hη) f] with x hx
  change RCLike.re (inner ℂ (f x) ((mulOp (mat b c δ η) (meas_mat b hb c δ η) (cM Kb B c δ η)
    (abs_mat_le b hKb hB hc hδ hη) f : Mass) x)) = _
  rw [hx, q_eq]
  rfl

include hb hKb hB hc hδ hη in
lemma integrable_q (f : Mass) : Integrable (fun x => q b c δ η x (f x)) dx :=
  (L2.integrable_inner (𝕜 := ℂ) f (qOp b hb hKb hB hc hδ hη f)).re.congr
    (q_ae b hb hKb hB hc hδ hη f)

/-- ∫ q(x, f x) dx = Re⟪f, M f⟫ for every f ∈ L²(Ω; ℂ²). -/
theorem integral_q_eq (f : Mass) :
    ∫ x, q b c δ η x (f x) ∂dx = (inner ℂ f (qOp b hb hKb hB hc hδ hη f)).re := by
  rw [L2.inner_def]
  have h := integral_re (L2.integrable_inner (𝕜 := ℂ) f (qOp b hb hKb hB hc hδ hη f))
  rw [← integral_congr_ae (q_ae b hb hKb hB hc hδ hη f)]
  exact h

end QOp

/-! ## 4. Integration by parts on trial fields -/

lemma partialD_mulC {f g : Point → ℂ} {x : Point} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Idx) :
    partialD i (fun y => f y * g y) x = partialD i f x * g x + f x * partialD i g x := by
  show fderiv ℝ (f * g) x (axis i) = fderiv ℝ f x (axis i) * g x + f x * fderiv ℝ g x (axis i)
  rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma hasFDeriv_ofReal {x : Point} (hb : DifferentiableAt ℝ b x) (k : Idx) :
    HasFDerivAt (fun y => (b y k : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k).comp
        (fderiv ℝ b x))) x :=
  Complex.ofRealCLM.hasFDerivAt.comp x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k).hasFDerivAt.comp x hb.hasFDerivAt)

lemma partialD_ofReal {x : Point} (hb : DifferentiableAt ℝ b x) (i k : Idx) :
    partialD i (fun y => (b y k : ℂ)) x = (partialD i b x k : ℂ) := by
  unfold partialD
  rw [(hasFDeriv_ofReal b hb k).fderiv]
  rfl

lemma lip_mul {f g : Point → ℂ} {Kf Kg Mf Mg : ℝ≥0} (hf : LipschitzWith Kf f)
    (hg : LipschitzWith Kg g) (hMf : ∀ x, ‖f x‖ ≤ Mf) (hMg : ∀ x, ‖g x‖ ≤ Mg) :
    LipschitzWith (Mf * Kg + Mg * Kf) (fun x => f x * g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have e : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [e]
  have h1 : ‖g x - g y‖ ≤ Kg * ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hg.dist_le_mul x y
  have h2 : ‖f x - f y‖ ≤ Kf * ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hf.dist_le_mul x y
  calc ‖f x * (g x - g y) + (f x - f y) * g y‖ ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ Mf * (Kg * ‖x - y‖) + (Kf * ‖x - y‖) * Mg :=
        add_le_add (mul_le_mul (hMf x) h1 (norm_nonneg _) Mf.2)
          (mul_le_mul h2 (hMg y) (norm_nonneg _) (by positivity))
    _ = ((Mf * Kg + Mg * Kf : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring

/-- Drift integrand Σ conj(∂ᵢU_k)·bᵢU_k. -/
def xp (U : Field ℂ) (x : Point) : ℂ :=
  ∑ i : Idx, ∑ k : Idx, conj (partialD i U x k) * ((b x i : ℂ) * U x k)

/-- Second transport integrand Σ conj(∂ᵢU_k)·Uᵢb_k. -/
def yp (U : Field ℂ) (x : Point) : ℂ :=
  ∑ i : Idx, ∑ k : Idx, conj (partialD i U x k) * (U x i * (b x k : ℂ))

/-- Strain integrand Σ conj(U_k)·(∂ᵢb_k)·Uᵢ. -/
def tp (U : Field ℂ) (x : Point) : ℂ :=
  ∑ k : Idx, ∑ i : Idx, conj (U x k) * ((partialD i b x k : ℂ) * U x i)

section Trial
variable {U : Field ℂ} (hU : LipSol U) (hb : Measurable b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B)
  {Kb : ℝ≥0} (hKb : LipschitzWith Kb b)

include hb in
lemma meas_bc (i : Idx) : Measurable fun x => (b x i : ℂ) :=
  Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp hb)

include hB in
lemma norm_bc_le (x : Point) (i : Idx) : ‖(b x i : ℂ)‖ ≤ B := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact hB x i

include hU hb hB in
lemma integrable_xp : Integrable (xp b U) := by
  obtain ⟨C, hC⟩ := hU.bound_partialD
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
  exact ((hU.integrable_comp k).bdd_mul (meas_bc b hb i).aestronglyMeasurable
    (ae_of_all _ fun x => norm_bc_le b hB x i)).bdd_mul
    (Complex.continuous_conj.measurable.comp (measurable_partialD U i k)).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hC i k x)

include hU hb hB in
lemma integrable_yp : Integrable (yp b U) := by
  obtain ⟨C, hC⟩ := hU.bound_partialD
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
  exact ((hU.integrable_comp i).mul_bdd (meas_bc b hb k).aestronglyMeasurable
    (ae_of_all _ fun x => norm_bc_le b hB x k)).bdd_mul
    (Complex.continuous_conj.measurable.comp (measurable_partialD U i k)).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hC i k x)

include hU hKb in
lemma integrable_tp : Integrable (tp b U) := by
  obtain ⟨D, hD⟩ := hU.bound
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => ?_
  exact ((hU.integrable_comp i).bdd_mul
    (Complex.measurable_ofReal.comp (meas_pd b i k)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      show ‖((partialD i b x k : ℝ) : ℂ)‖ ≤ (Kb : ℝ)
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_partialD_le b hKb i k x)).bdd_mul
    (Complex.continuous_conj.comp ((continuous_apply k).comp hU.continuous)).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hD k x)

include hU in
lemma vanish_off {x : Point} (hx : x ∉ Ω) (k : Idx) : U x k = 0 := by
  rw [hU.2.2.1 x hx]; rfl

lemma conj_integrable {μ : Measure Point} {f : Point → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => conj (f x)) μ :=
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf).congr (ae_of_all _ fun _ => rfl)

include hU hB hKb in
/-- Lipschitz data of the IBP: components of U, of b, and their products. -/
lemma lip_data : ∃ KU : Idx → ℝ≥0, (∀ k, LipschitzWith (KU k) (fun x => U x k)) ∧
    ∃ M : ℝ≥0, (∀ x k, ‖U x k‖ ≤ M) ∧ (∀ x k, ‖(b x k : ℂ)‖ ≤ B.toNNReal) ∧
      ∀ k, LipschitzWith (1 * (1 * Kb)) (fun y => (b y k : ℂ)) := by
  choose KU hKU using hU.comp_lip
  obtain ⟨D, hD⟩ := hU.bound
  refine ⟨KU, hKU, D.toNNReal, fun x k => (hD k x).trans (Real.le_coe_toNNReal D),
    fun x k => (norm_bc_le b hB x k).trans (Real.le_coe_toNNReal B), fun k => ?_⟩
  exact Complex.isometry_ofReal.lipschitz.comp ((LipschitzWith.eval k).comp hKb)

include hU hB hKb in
/-- **Drift is skew**: ∫ (xp + conj xp) = 0 over the plane, from div b = 0 a.e. on Ω. -/
lemma ibp_x (hdiv : ∀ᵐ x ∂dx, partialD 0 b x 0 + partialD 1 b x 1 = 0) :
    ∫ x, (xp b U x + conj (xp b U x)) = 0 := by
  obtain ⟨KU, hKU, M, hM, hbM, hbl⟩ := lip_data b hU hB hKb
  have hcpt := hU.comp_cpt
  have hg : ∀ i k, LipschitzWith _ (fun y => (b y i : ℂ) * U y k) := fun i k =>
    lip_mul (hbl i) (hKU k) (fun x => hbM x i) (fun x => hM x k)
  have hsum : ∫ x, ∑ i : Idx, ∑ k : Idx,
      (conj (partialD i (fun y => U y k) x) * ((b x i : ℂ) * U x k) +
        conj (U x k) * partialD i (fun y => (b y i : ℂ) * U y k) x) = 0 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      HQ.integrable_ibp (hKU k) (hcpt k) (hg i k) i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => HQ.integrable_ibp (hKU k) (hcpt k) (hg i k) i]
    exact Finset.sum_eq_zero fun k _ => HQ.ibp_zero (hKU k) (hcpt k) (hg i k) i
  rw [← hsum]
  refine integral_congr_ae ?_
  have hdivb : ∀ᵐ x ∂(volume : Measure Point), x ∈ Ω →
      partialD 0 b x 0 + partialD 1 b x 1 = 0 := by
    rw [dx, ae_restrict_iff' isOpen_Ω.measurableSet] at hdiv
    exact hdiv
  filter_upwards [hU.ae_diff, hKb.ae_differentiableAt (μ := volume), hdivb] with x hUx hbx hdx
  have hUk : ∀ k, DifferentiableAt ℝ (fun y => U y k) x := fun k => differentiableAt_pi.1 hUx k
  have hd : ∀ i k, partialD i (fun y => (b y i : ℂ) * U y k) x =
      (partialD i b x i : ℂ) * U x k + (b x i : ℂ) * partialD i U x k := by
    intro i k
    rw [partialD_mulC (hasFDeriv_ofReal b hbx i).differentiableAt (hUk k), partialD_ofReal b hbx,
      partialD_comp hUx]
  have hc' : ∀ i k, partialD i (fun y => U y k) x = partialD i U x k :=
    fun i k => partialD_comp hUx i k
  simp only [xp, hd, hc']
  by_cases hxΩ : x ∈ Ω
  · have hc : (partialD 0 b x 0 : ℂ) + (partialD 1 b x 1 : ℂ) = 0 := by exact_mod_cast hdx hxΩ
    simp only [Fin.sum_univ_two, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    linear_combination (-(conj (U x 0) * U x 0 + conj (U x 1) * U x 1)) * hc
  · simp [vanish_off hU hxΩ]

include hU hB hKb in
/-- **The strain term**: ∫ (yp + tp) = 0 over the plane, from div U = 0 a.e. on Ω. -/
lemma ibp_y : ∫ x, (yp b U x + tp b U x) = 0 := by
  obtain ⟨KU, hKU, M, hM, hbM, hbl⟩ := lip_data b hU hB hKb
  have hcpt := hU.comp_cpt
  have hg : ∀ i k, LipschitzWith _ (fun y => U y i * (b y k : ℂ)) := fun i k =>
    lip_mul (hKU i) (hbl k) (fun x => hM x i) (fun x => hbM x k)
  have hsum : ∫ x, ∑ i : Idx, ∑ k : Idx,
      (conj (partialD i (fun y => U y k) x) * (U x i * (b x k : ℂ)) +
        conj (U x k) * partialD i (fun y => U y i * (b y k : ℂ)) x) = 0 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      HQ.integrable_ibp (hKU k) (hcpt k) (hg i k) i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => HQ.integrable_ibp (hKU k) (hcpt k) (hg i k) i]
    exact Finset.sum_eq_zero fun k _ => HQ.ibp_zero (hKU k) (hcpt k) (hg i k) i
  rw [← hsum]
  refine integral_congr_ae ?_
  have hdivU : ∀ᵐ x ∂(volume : Measure Point), x ∈ Ω →
      partialD 0 U x 0 + partialD 1 U x 1 = 0 := by
    have h := hU.2.2.2
    rw [dx, ae_restrict_iff' isOpen_Ω.measurableSet] at h
    exact h
  filter_upwards [hU.ae_diff, hKb.ae_differentiableAt (μ := volume), hdivU] with x hUx hbx hdx
  have hUk : ∀ k, DifferentiableAt ℝ (fun y => U y k) x := fun k => differentiableAt_pi.1 hUx k
  have hd : ∀ i k, partialD i (fun y => U y i * (b y k : ℂ)) x =
      partialD i U x i * (b x k : ℂ) + U x i * (partialD i b x k : ℂ) := by
    intro i k
    rw [partialD_mulC (hUk i) (hasFDeriv_ofReal b hbx k).differentiableAt, partialD_ofReal b hbx,
      partialD_comp hUx]
  have hc' : ∀ i k, partialD i (fun y => U y k) x = partialD i U x k :=
    fun i k => partialD_comp hUx i k
  simp only [yp, tp, hd, hc']
  by_cases hxΩ : x ∈ Ω
  · have hc := hdx hxΩ
    simp only [Fin.sum_univ_two]
    linear_combination (-(conj (U x 0) * (b x 0 : ℂ) + conj (U x 1) * (b x 1 : ℂ))) * hc
  · simp [vanish_off hU hxΩ]

include hU in
lemma integral_dx {F : Point → ℂ} (hF : ∀ x, (∀ k, U x k = 0) → F x = 0) :
    ∫ x, F x ∂dx = ∫ x, F x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x (vanish_off hU hx)

end Trial

/-! ## 5. The lower form on trial fields, then on V_κ -/

section Main
variable (κ : ℝ) [Fact (0 < κ)] (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B)
  {Kb : ℝ≥0} (hKb : LipschitzWith Kb b)
  (hdiv : ∀ᵐ x ∂dx, partialD 0 b x 0 + partialD 1 b x 1 = 0)
  {c δ η : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 < η)

include hKb hdiv hc hδ hη in
/-- **The rotated lower form on trial fields.** -/
theorem trial_le (u : TestSol κ) :
    -η * ‖γ₀ κ u‖ ^ 2 + ∫ x, q b c δ η x (vec u.val x) ∂dx ≤
      ((1 - (δ : ℂ) * Complex.I) *
        ((c : ℂ) * inner ℂ (toVκ κ u) (transOp κ b hb B hB (toVκ κ u)))).re := by
  have hU := u.lip
  set U := u.val with hUdef
  have iX : Integrable (xp b U) dx := (integrable_xp b hU hb hB).restrict
  have iY : Integrable (yp b U) dx := (integrable_yp b hU hb hB).restrict
  have iT : Integrable (tp b U) dx := (integrable_tp b hU hKb).restrict
  have hin : inner ℂ (toVκ κ u) (transOp κ b hb B hB (toVκ κ u)) =
      -(∫ x, xp b U x ∂dx + ∫ x, yp b U x ∂dx) := by
    rw [inner_transOp_toVκ, ← integral_add iX iY]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [xp, yp, mul_add, Finset.sum_add_distrib]
    rfl
  -- Re X = 0
  have hX0 : ∫ x, (xp b U x + conj (xp b U x)) ∂dx = 0 := by
    rw [integral_dx hU (F := fun x => xp b U x + conj (xp b U x))
      (fun x h => by simp [xp, h])]
    exact ibp_x b hU hB hKb hdiv
  rw [integral_add iX (conj_integrable iX), integral_conj] at hX0
  have hXre : (∫ x, xp b U x ∂dx).re = 0 := by
    have h := congrArg Complex.re hX0
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h
    linarith
  -- Y = −T
  have hYT : ∫ x, (yp b U x + tp b U x) ∂dx = 0 := by
    rw [integral_dx hU (F := fun x => yp b U x + tp b U x) (fun x h => by simp [yp, tp, h])]
    exact ibp_y b hU hB hKb
  rw [integral_add iY iT] at hYT
  have hY : ∫ x, yp b U x ∂dx = -∫ x, tp b U x ∂dx := eq_neg_of_add_eq_zero_left hYT
  -- pointwise inequality
  have hpt : ∀ x, q b c δ η x (vec U x) - η * ∑ i : Idx, ∑ k : Idx, ‖partialD i U x k‖ ^ 2 ≤
      -(δ * c) * (xp b U x).im + c * (tp b U x).re + δ * c * (tp b U x).im := by
    intro x
    have h := pt_ineq hc hδ hη (U x) (fun i k => partialD i U x k) (b x)
      (fun k i => partialD i b x k)
    have hn : ‖vec U x‖ ^ 2 = ‖U x 0‖ ^ 2 + ‖U x 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    simp only [q, hn, vec_apply]
    exact h
  -- integrability of the two sides
  have iQ : Integrable (fun x => q b c δ η x (vec U x)) dx := by
    refine (integrable_q b hb hKb hB hc hδ hη (ι₀ κ u)).congr ?_
    filter_upwards [coeFn_ι₀ₗ κ u] with x hx
    rw [ι₀_apply, hx]
  have iG : Integrable (fun x => ∑ i : Idx, ∑ k : Idx, ‖partialD i U x k‖ ^ 2) dx := by
    refine ((memLp_gvec hU).integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun x => ?_)
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, gvec_apply]
  have hmono := integral_mono (iQ.sub (iG.const_mul η))
    (((iX.im.const_mul (-(δ * c))).add (iT.re.const_mul c)).add (iT.im.const_mul (δ * c))) hpt
  simp only [Pi.sub_apply, Pi.add_apply] at hmono
  have i1 : Integrable (fun x => -(δ * c) * RCLike.im (xp b U x)) dx := iX.im.const_mul _
  have i2 : Integrable (fun x => c * RCLike.re (tp b U x)) dx := iT.re.const_mul _
  have i3 : Integrable (fun x => δ * c * RCLike.im (tp b U x)) dx := iT.im.const_mul _
  have i12 : Integrable (fun x => -(δ * c) * RCLike.im (xp b U x) + c * RCLike.re (tp b U x)) dx :=
    i1.add i2
  rw [integral_sub iQ (iG.const_mul η), integral_const_mul, integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_im iX, integral_re iT, integral_im iT] at hmono
  have hG : ‖γ₀ κ u‖ ^ 2 = ∫ x, ∑ i : Idx, ∑ k : Idx, ‖partialD i U x k‖ ^ 2 ∂dx := by
    rw [γ₀_apply, norm_γ₀ₗ_sq]
  rw [re_rot, hin, hY]
  simp only [Complex.neg_re, Complex.add_re, Complex.neg_im, Complex.add_im, hXre]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hmono
  rw [hG]
  nlinarith [hmono]

include hKb hdiv hc hδ hη in
/-- **The rotated lower form of the transport term on V_κ** (paper §14.1, first step):
−η‖γ w‖² + ∫_Ω q(x, (ι w)(x)) dx ≤ Re[(1 − iδ)·c·⟨w, 𝒯(b) w⟩]. -/
theorem drift_strain_lower (w : Vκ κ) :
    -η * ‖γ κ w‖ ^ 2 + ∫ x, q b c δ η x ((ι κ w : Mass) x) ∂dx ≤
      ((1 - (δ : ℂ) * Complex.I) * ((c : ℂ) * inner ℂ w (transOp κ b hb B hB w))).re := by
  rw [integral_q_eq b hb hKb hB hc hδ hη]
  set Q := qOp b hb hKb hB hc hδ hη
  have hcl : IsClosed {v : Completion (TestSol κ) |
      -η * ‖γ κ v‖ ^ 2 + (inner ℂ (ι κ v) (Q (ι κ v))).re ≤
        ((1 - (δ : ℂ) * Complex.I) * ((c : ℂ) * inner ℂ (v : Vκ κ) (transOp κ b hb B hB v))).re} := by
    refine isClosed_le ?_ ?_
    · exact (continuous_const.mul (((γ κ).continuous.norm).pow 2)).add
        (Complex.continuous_re.comp (((ι κ).continuous).inner (Q.continuous.comp (ι κ).continuous)))
    · exact Complex.continuous_re.comp (continuous_const.mul (continuous_const.mul
        ((continuous_id (X := Vκ κ)).inner (transOp κ b hb B hB).continuous)))
  refine Completion.induction_on (p := fun v : Completion (TestSol κ) =>
    -η * ‖γ κ v‖ ^ 2 + (inner ℂ (ι κ v) (Q (ι κ v))).re ≤
      ((1 - (δ : ℂ) * Complex.I) * ((c : ℂ) * inner ℂ (v : Vκ κ) (transOp κ b hb B hB v))).re)
    w hcl fun u => ?_
  change -η * ‖γ κ (toVκ κ u)‖ ^ 2 + (inner ℂ (ι κ (toVκ κ u)) (Q (ι κ (toVκ κ u)))).re ≤
    ((1 - (δ : ℂ) * Complex.I) * ((c : ℂ) * inner ℂ (toVκ κ u) (transOp κ b hb B hB (toVκ κ u)))).re
  rw [γ_toVκ, ι_toVκ, ← integral_q_eq b hb hKb hB hc hδ hη]
  have he : ∫ x, q b c δ η x ((ι₀ κ u : Mass) x) ∂dx = ∫ x, q b c δ η x (vec u.val x) ∂dx := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ι₀ₗ κ u] with x hx
    rw [ι₀_apply, hx]
  rw [he]
  exact trial_le b κ hb B hB hKb hdiv hc hδ hη u

end Main

/-- **Gradient and mass parts of the rotated form**:
Re[(1 − iδ)(⟨w, 𝒢w⟩ + iω⟨w, 𝒩w⟩)] = ‖γ w‖² + δω‖ι w‖². -/
lemma inner_self_C {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K v

theorem grad_mass_rot (κ : ℝ) [Fact (0 < κ)] (δ ω : ℝ) (w : Vκ κ) :
    ((1 - (δ : ℂ) * Complex.I) *
      (inner ℂ w (gradOp κ w) + ((ω : ℂ) * Complex.I) * inner ℂ w (massOp κ w))).re =
      ‖γ κ w‖ ^ 2 + δ * ω * ‖ι κ w‖ ^ 2 := by
  rw [inner_gradOp, inner_massOp, inner_self_C, inner_self_C]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.mul_im, Complex.sub_im,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im]
  ring

end DriftStrain
end VK
end Karman.Wake

#print axioms Karman.Wake.VK.DriftStrain.pt_ineq
#print axioms Karman.Wake.VK.DriftStrain.integral_q_eq
#print axioms Karman.Wake.VK.DriftStrain.ibp_x
#print axioms Karman.Wake.VK.DriftStrain.ibp_y
#print axioms Karman.Wake.VK.DriftStrain.trial_le
#print axioms Karman.Wake.VK.DriftStrain.drift_strain_lower
#print axioms Karman.Wake.VK.DriftStrain.grad_mass_rot
