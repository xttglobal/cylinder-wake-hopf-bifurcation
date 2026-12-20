import Mathlib

/-! # Functions on the half strip with exponentially weighted derivative bounds

The base stream in the wake frame is Ψ = y + p(ξ, θ) with ξ = log r and θ the polar angle in (0, π)
(`BaseFlow.lean`). Its velocity has size at most (|∂_ξ p| + |∂_θ p|)/r, so what is needed of p is a bound
‖Dp(ξ, θ)‖ ≤ C e^ξ on the half strip 0 < ξ, 0 < θ < π, off finitely many lines ξ = const and θ = const.

`Tame a f` says: off finitely many such lines, f is differentiable on the strip and both |f| and ‖Df‖ are at
most C e^{aξ}. The class is closed under sums, products (exponents add), finite sums, constants, and composition
with a function of one variable that is differentiable with bounded value and derivative on [0, ∞) (`Good1`).
A function of ξ alone or θ alone that is differentiable off finitely many points with bounded value and
derivative there (`Pw1`) is `Tame 0`. `Spl` is the class of compactly supported piecewise-smooth functions of
one variable that contains the Cox–de Boor B-splines.
-/

noncomputable section
namespace Karman.Wake.BaseBound
open Real Filter Set
open scoped Topology

/-- The open half strip 0 < ξ, 0 < θ < π. -/
def strip : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.2 < π}

lemma isOpen_strip : IsOpen strip :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

lemma norm_smul_clm_le {𝕂 : Type*} [RCLike 𝕂] (c : 𝕂) (L : ℝ × ℝ →L[ℝ] 𝕂) :
    ‖c • L‖ ≤ ‖c‖ * ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => by
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _)

lemma norm_smul_clm_le' (c : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) : ‖c • L‖ ≤ |c| * ‖L‖ := by
  simpa [Real.norm_eq_abs] using norm_smul_clm_le c L

section Tame
variable {𝕂 : Type*} [RCLike 𝕂]

/-- Off finitely many lines ξ ∈ Kξ, θ ∈ Kθ of the strip, f is differentiable and |f|, ‖Df‖ ≤ C e^{aξ}. -/
def Tame (a : ℝ) (f : ℝ × ℝ → 𝕂) : Prop :=
  ∃ Kξ Kθ : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ strip, q.1 ∉ Kξ → q.2 ∉ Kθ →
    DifferentiableAt ℝ f q ∧ ‖f q‖ ≤ C * exp (a * q.1) ∧ ‖fderiv ℝ f q‖ ≤ C * exp (a * q.1)

lemma Tame.mono {a b : ℝ} {f : ℝ × ℝ → 𝕂} (hab : a ≤ b) (h : Tame a f) : Tame b f := by
  obtain ⟨Kξ, Kθ, C, hC, h⟩ := h
  refine ⟨Kξ, Kθ, C, hC, fun q hq h1 h2 => ?_⟩
  obtain ⟨hd, hv, hD⟩ := h q hq h1 h2
  have he : exp (a * q.1) ≤ exp (b * q.1) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hq.1.le)
  exact ⟨hd, hv.trans (mul_le_mul_of_nonneg_left he hC), hD.trans (mul_le_mul_of_nonneg_left he hC)⟩

lemma Tame.of_eq {a b : ℝ} {f : ℝ × ℝ → 𝕂} (h : a = b) (hf : Tame a f) : Tame b f := h ▸ hf

lemma Tame.congr {a : ℝ} {f g : ℝ × ℝ → 𝕂} (hfg : ∀ q ∈ strip, f q = g q) (h : Tame a f) :
    Tame a g := by
  obtain ⟨Kξ, Kθ, C, hC, h⟩ := h
  refine ⟨Kξ, Kθ, C, hC, fun q hq h1 h2 => ?_⟩
  obtain ⟨hd, hv, hD⟩ := h q hq h1 h2
  have he : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (isOpen_strip.mem_nhds hq) hfg
  refine ⟨hd.congr_of_eventuallyEq he.symm, ?_, ?_⟩
  · rw [← hfg q hq]; exact hv
  · rw [← he.fderiv_eq]; exact hD

lemma Tame.zero (a : ℝ) : Tame a (fun _ : ℝ × ℝ => (0 : 𝕂)) :=
  ⟨∅, ∅, 0, le_rfl, fun q _ _ _ => ⟨differentiableAt_const _, by simp, by simp⟩⟩

lemma Tame.const (c : 𝕂) : Tame 0 (fun _ : ℝ × ℝ => c) :=
  ⟨∅, ∅, ‖c‖, norm_nonneg _, fun q _ _ _ => ⟨differentiableAt_const _, by simp, by simp⟩⟩

lemma Tame.add {a : ℝ} {f g : ℝ × ℝ → 𝕂} (hf : Tame a f) (hg : Tame a g) :
    Tame a (fun q => f q + g q) := by
  obtain ⟨K1, L1, C1, hC1, h1⟩ := hf
  obtain ⟨K2, L2, C2, hC2, h2⟩ := hg
  refine ⟨K1 ∪ K2, L1 ∪ L2, C1 + C2, add_nonneg hC1 hC2, fun q hq hk hl => ?_⟩
  simp only [Finset.mem_union, not_or] at hk hl
  obtain ⟨d1, v1, D1⟩ := h1 q hq hk.1 hl.1
  obtain ⟨d2, v2, D2⟩ := h2 q hq hk.2 hl.2
  refine ⟨d1.add d2, (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add v1 v2), ?_⟩
  have hd : HasFDerivAt (fun q => f q + g q) (fderiv ℝ f q + fderiv ℝ g q) q :=
    d1.hasFDerivAt.add d2.hasFDerivAt
  rw [hd.fderiv]
  exact (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add D1 D2)

lemma Tame.mul {a b : ℝ} {f g : ℝ × ℝ → 𝕂} (hf : Tame a f) (hg : Tame b g) :
    Tame (a + b) (fun q => f q * g q) := by
  obtain ⟨K1, L1, C1, hC1, h1⟩ := hf
  obtain ⟨K2, L2, C2, hC2, h2⟩ := hg
  refine ⟨K1 ∪ K2, L1 ∪ L2, 2 * (C1 * C2), by positivity, fun q hq hk hl => ?_⟩
  simp only [Finset.mem_union, not_or] at hk hl
  obtain ⟨d1, v1, D1⟩ := h1 q hq hk.1 hl.1
  obtain ⟨d2, v2, D2⟩ := h2 q hq hk.2 hl.2
  have hE : exp ((a + b) * q.1) = exp (a * q.1) * exp (b * q.1) := by rw [add_mul, exp_add]
  have ea := (exp_pos (a * q.1)).le
  have eb := (exp_pos (b * q.1)).le
  have n1 := norm_nonneg (f q)
  have n2 := norm_nonneg (g q)
  have m1 := norm_nonneg (fderiv ℝ f q)
  have m2 := norm_nonneg (fderiv ℝ g q)
  have P : 0 ≤ C1 * C2 * (exp (a * q.1) * exp (b * q.1)) := by positivity
  refine ⟨d1.mul d2, ?_, ?_⟩
  · rw [norm_mul, hE]
    have : ‖f q‖ * ‖g q‖ ≤ (C1 * exp (a * q.1)) * (C2 * exp (b * q.1)) :=
      mul_le_mul v1 v2 n2 (by positivity)
    nlinarith
  · have hd : HasFDerivAt (fun q => f q * g q) (f q • fderiv ℝ g q + g q • fderiv ℝ f q) q :=
      d1.hasFDerivAt.mul d2.hasFDerivAt
    rw [hd.fderiv, hE]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_smul_clm_le _ _) (norm_smul_clm_le _ _)).trans ?_
    have u1 : ‖f q‖ * ‖fderiv ℝ g q‖ ≤ (C1 * exp (a * q.1)) * (C2 * exp (b * q.1)) :=
      mul_le_mul v1 D2 m2 (by positivity)
    have u2 : ‖g q‖ * ‖fderiv ℝ f q‖ ≤ (C2 * exp (b * q.1)) * (C1 * exp (a * q.1)) :=
      mul_le_mul v2 D1 m1 (by positivity)
    nlinarith

lemma Tame.const_mul {a : ℝ} {f : ℝ × ℝ → 𝕂} (c : 𝕂) (hf : Tame a f) :
    Tame a (fun q => c * f q) :=
  Tame.of_eq (zero_add a) ((Tame.const c).mul hf)

lemma Tame.mul_const {a : ℝ} {f : ℝ × ℝ → 𝕂} (c : 𝕂) (hf : Tame a f) :
    Tame a (fun q => f q * c) :=
  Tame.of_eq (add_zero a) (hf.mul (Tame.const c))

lemma Tame.div_const {a : ℝ} {f : ℝ × ℝ → 𝕂} (c : 𝕂) (hf : Tame a f) :
    Tame a (fun q => f q / c) :=
  (hf.mul_const c⁻¹).congr fun q _ => (div_eq_mul_inv _ _).symm

lemma Tame.neg {a : ℝ} {f : ℝ × ℝ → 𝕂} (hf : Tame a f) : Tame a (fun q => -f q) :=
  (hf.const_mul (-1)).congr fun q _ => by ring

lemma Tame.sub {a : ℝ} {f g : ℝ × ℝ → 𝕂} (hf : Tame a f) (hg : Tame a g) :
    Tame a (fun q => f q - g q) :=
  (hf.add hg.neg).congr fun q _ => by ring

lemma Tame.sum {ι : Type*} (s : Finset ι) {a : ℝ} {f : ι → ℝ × ℝ → 𝕂}
    (h : ∀ i ∈ s, Tame a (f i)) : Tame a (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.zero (𝕂 := 𝕂) a
  | insert j s hj ih =>
    have := (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine Tame.congr (fun q _ => ?_) this
    rw [Finset.sum_insert hj]

lemma Tame.pow {a : ℝ} {f : ℝ × ℝ → 𝕂} (hf : Tame a f) (n : ℕ) :
    Tame (n * a) (fun q => f q ^ n) := by
  induction n with
  | zero => simpa using Tame.const (1 : 𝕂)
  | succ n ih =>
    refine Tame.of_eq (by push_cast; ring) ((ih.mul hf).congr fun q _ => ?_)
    rw [pow_succ]

lemma Tame.ite_zero {a : ℝ} {f : ℝ × ℝ → 𝕂} (P : Prop) [Decidable P] (h : ¬P → Tame a f) :
    Tame a (fun q => if P then 0 else f q) := by
  by_cases hP : P
  · simpa [hP] using Tame.zero (𝕂 := 𝕂) a
  · simpa [hP] using h hP

end Tame

/-! ## Elementary members -/

lemma Tame.fst : Tame 1 (fun q : ℝ × ℝ => q.1) := by
  refine ⟨∅, ∅, 1, zero_le_one, fun q hq _ _ => ⟨differentiableAt_fst, ?_, ?_⟩⟩
  · rw [Real.norm_eq_abs, abs_of_pos hq.1, one_mul, one_mul]
    linarith [add_one_le_exp q.1]
  · rw [hasFDerivAt_fst.fderiv, one_mul, one_mul]
    exact (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ).trans (one_le_exp hq.1.le)

lemma Tame.snd : Tame 0 (fun q : ℝ × ℝ => q.2) := by
  refine ⟨∅, ∅, π, pi_pos.le, fun q hq _ _ => ⟨differentiableAt_snd, ?_, ?_⟩⟩
  · rw [Real.norm_eq_abs, abs_of_pos hq.2.1, zero_mul, exp_zero, mul_one]
    exact hq.2.2.le
  · rw [hasFDerivAt_snd.fderiv, zero_mul, exp_zero, mul_one]
    exact (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ).trans (by linarith [pi_gt_three])

lemma Tame.expFst (c : ℝ) : Tame c (fun q : ℝ × ℝ => exp (c * q.1)) := by
  refine ⟨∅, ∅, 1 + |c|, by positivity, fun q hq _ _ => ?_⟩
  have hd : HasFDerivAt (fun q : ℝ × ℝ => exp (c * q.1))
      (exp (c * q.1) • (c • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    (hasFDerivAt_fst.const_mul c).exp
  have he := (exp_pos (c * q.1)).le
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    nlinarith [abs_nonneg c]
  · rw [hd.fderiv]
    refine (norm_smul_clm_le' _ _).trans ?_
    rw [abs_of_pos (exp_pos _)]
    have h0 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (abs_nonneg c)
    have h1 : ‖c • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ |c| :=
      (norm_smul_clm_le' _ _).trans (by linarith)
    nlinarith [norm_nonneg (c • ContinuousLinearMap.fst ℝ ℝ ℝ)]

lemma Tame.ofReal {a : ℝ} {f : ℝ × ℝ → ℝ} (hf : Tame a f) :
    Tame a (fun q => ((f q : ℝ) : ℂ)) := by
  obtain ⟨K, L, C, hC, h⟩ := hf
  refine ⟨K, L, C, hC, fun q hq hk hl => ?_⟩
  obtain ⟨d, v, D⟩ := h q hq hk hl
  have hd : HasFDerivAt (fun q => ((f q : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f q)) q :=
    Complex.ofRealCLM.hasFDerivAt.comp q d.hasFDerivAt
  refine ⟨hd.differentiableAt, by rw [Complex.norm_real]; exact v, ?_⟩
  rw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.ofRealCLM_norm, one_mul]
  exact D

lemma Tame.re {a : ℝ} {f : ℝ × ℝ → ℂ} (hf : Tame a f) : Tame a (fun q => (f q).re) := by
  obtain ⟨K, L, C, hC, h⟩ := hf
  refine ⟨K, L, C, hC, fun q hq hk hl => ?_⟩
  obtain ⟨d, v, D⟩ := h q hq hk hl
  have hd : HasFDerivAt (fun q => (f q).re) (Complex.reCLM.comp (fderiv ℝ f q)) q :=
    Complex.reCLM.hasFDerivAt.comp q d.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans v
  rw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.reCLM_norm, one_mul]
  exact D

/-- e^{cθ} for purely imaginary c. -/
lemma Tame.cexp_snd (c : ℂ) (hc : c.re = 0) :
    Tame 0 (fun q : ℝ × ℝ => Complex.exp (c * (q.2 : ℂ))) := by
  refine ⟨∅, ∅, 1 + ‖c‖, by positivity, fun q hq _ _ => ?_⟩
  have h0 : HasFDerivAt (fun q : ℝ × ℝ => ((q.2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    Complex.ofRealCLM.hasFDerivAt.comp q hasFDerivAt_snd
  have hd := (h0.const_mul c).cexp
  have hn : ‖Complex.exp (c * (q.2 : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp [hc]
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [hn, zero_mul, exp_zero, mul_one]; linarith [norm_nonneg c]
  · rw [hd.fderiv, zero_mul, exp_zero, mul_one]
    refine (norm_smul_clm_le _ _).trans ?_
    rw [hn, one_mul]
    refine (norm_smul_clm_le _ _).trans ?_
    have : ‖Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [Complex.ofRealCLM_norm, one_mul]; exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
    nlinarith [norm_nonneg c]

/-! ## One-variable classes -/

/-- Differentiable on [0, ∞) with bounded value and derivative. -/
def Good1 (F : ℝ → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ x, 0 ≤ x → DifferentiableAt ℝ F x ∧ |F x| ≤ C ∧ |deriv F x| ≤ C

/-- Differentiable on (0, ∞) off a finite set, with bounded value and derivative there. -/
def Pw1 (F : ℝ → ℝ) : Prop :=
  ∃ K : Finset ℝ, ∃ C, 0 ≤ C ∧ ∀ x, 0 < x → x ∉ K → DifferentiableAt ℝ F x ∧ |F x| ≤ C ∧ |deriv F x| ≤ C

lemma Tame.comp {a : ℝ} {F : ℝ → ℝ} {g : ℝ × ℝ → ℝ} (hF : Good1 F) (ha : 0 ≤ a) (hg : Tame a g)
    (hpos : ∀ q ∈ strip, 0 ≤ g q) : Tame a (fun q => F (g q)) := by
  obtain ⟨CF, hCF, hF⟩ := hF
  obtain ⟨K, L, C, hC, h⟩ := hg
  refine ⟨K, L, CF * (1 + C), by positivity, fun q hq hk hl => ?_⟩
  obtain ⟨d, v, D⟩ := h q hq hk hl
  obtain ⟨dF, vF, DF⟩ := hF (g q) (hpos q hq)
  have he : 1 ≤ exp (a * q.1) := one_le_exp (mul_nonneg ha hq.1.le)
  have hd : HasFDerivAt (fun q => F (g q)) (deriv F (g q) • fderiv ℝ g q) q :=
    dF.hasDerivAt.comp_hasFDerivAt q d.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [Real.norm_eq_abs]
    nlinarith [mul_nonneg hCF hC]
  · rw [hd.fderiv]
    refine (norm_smul_clm_le' _ _).trans ?_
    have := mul_le_mul DF D (norm_nonneg _) hCF
    nlinarith [mul_nonneg hCF (exp_pos (a * q.1)).le, abs_nonneg (deriv F (g q))]

lemma Tame.pw_fst {F : ℝ → ℝ} (hF : Pw1 F) : Tame 0 (fun q : ℝ × ℝ => F q.1) := by
  obtain ⟨K, C, hC, h⟩ := hF
  refine ⟨K, ∅, C, hC, fun q hq hk _ => ?_⟩
  obtain ⟨d, v, D⟩ := h q.1 hq.1 hk
  have hd : HasFDerivAt (fun q : ℝ × ℝ => F q.1) (deriv F q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    d.hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst
  refine ⟨hd.differentiableAt, by simpa using v, ?_⟩
  rw [hd.fderiv, zero_mul, exp_zero, mul_one]
  refine (norm_smul_clm_le' _ _).trans ?_
  have := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  nlinarith [abs_nonneg (deriv F q.1)]

lemma Tame.pw_snd {F : ℝ → ℝ} (hF : Pw1 F) : Tame 0 (fun q : ℝ × ℝ => F q.2) := by
  obtain ⟨K, C, hC, h⟩ := hF
  refine ⟨∅, K, C, hC, fun q hq _ hk => ?_⟩
  obtain ⟨d, v, D⟩ := h q.2 hq.2.1 hk
  have hd : HasFDerivAt (fun q : ℝ × ℝ => F q.2) (deriv F q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    d.hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd
  refine ⟨hd.differentiableAt, by simpa using v, ?_⟩
  rw [hd.fderiv, zero_mul, exp_zero, mul_one]
  refine (norm_smul_clm_le' _ _).trans ?_
  have := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  nlinarith [abs_nonneg (deriv F q.2)]

/-! ### `Good1` -/

lemma Good1.congr {F G : ℝ → ℝ} (h : ∀ x, F x = G x) (hF : Good1 F) : Good1 G := by
  have : F = G := funext h
  exact this ▸ hF

lemma Good1.const (c : ℝ) : Good1 (fun _ => c) :=
  ⟨|c|, abs_nonneg c, fun x _ => ⟨differentiableAt_const _, le_rfl, by simp⟩⟩

lemma Good1.add {F G : ℝ → ℝ} (hF : Good1 F) (hG : Good1 G) : Good1 (fun x => F x + G x) := by
  obtain ⟨C1, h1, hF⟩ := hF
  obtain ⟨C2, h2, hG⟩ := hG
  refine ⟨C1 + C2, add_nonneg h1 h2, fun x hx => ?_⟩
  obtain ⟨d1, v1, D1⟩ := hF x hx
  obtain ⟨d2, v2, D2⟩ := hG x hx
  refine ⟨d1.add d2, (abs_add_le _ _).trans (add_le_add v1 v2), ?_⟩
  have hd : HasDerivAt (fun x => F x + G x) (deriv F x + deriv G x) x :=
    d1.hasDerivAt.add d2.hasDerivAt
  rw [hd.deriv]
  exact (abs_add_le _ _).trans (add_le_add D1 D2)

lemma Good1.mul {F G : ℝ → ℝ} (hF : Good1 F) (hG : Good1 G) : Good1 (fun x => F x * G x) := by
  obtain ⟨C1, h1, hF⟩ := hF
  obtain ⟨C2, h2, hG⟩ := hG
  refine ⟨2 * (C1 * C2), by positivity, fun x hx => ?_⟩
  obtain ⟨d1, v1, D1⟩ := hF x hx
  obtain ⟨d2, v2, D2⟩ := hG x hx
  refine ⟨d1.mul d2, ?_, ?_⟩
  · rw [abs_mul]
    have := mul_le_mul v1 v2 (abs_nonneg _) h1
    nlinarith [mul_nonneg h1 h2]
  · have hd : HasDerivAt (fun x => F x * G x) (deriv F x * G x + F x * deriv G x) x :=
      d1.hasDerivAt.mul d2.hasDerivAt
    rw [hd.deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have u1 := mul_le_mul D1 v2 (abs_nonneg _) h1
    have u2 := mul_le_mul v1 D2 (abs_nonneg _) h1
    nlinarith

lemma Good1.const_mul {F : ℝ → ℝ} (c : ℝ) (hF : Good1 F) : Good1 (fun x => c * F x) :=
  (Good1.const c).mul hF

lemma Good1.div_const {F : ℝ → ℝ} (c : ℝ) (hF : Good1 F) : Good1 (fun x => F x / c) :=
  ((Good1.const c⁻¹).mul hF).congr fun x => by rw [div_eq_mul_inv, mul_comm]

lemma Good1.sub {F G : ℝ → ℝ} (hF : Good1 F) (hG : Good1 G) : Good1 (fun x => F x - G x) :=
  (hF.add (hG.const_mul (-1))).congr fun x => by ring

lemma Good1.comp_mul {F : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : Good1 F) : Good1 (fun x => F (c * x)) := by
  obtain ⟨C, hC, h⟩ := hF
  refine ⟨C * (1 + c), by positivity, fun x hx => ?_⟩
  obtain ⟨d, v, D⟩ := h (c * x) (mul_nonneg hc hx)
  have h2 : HasDerivAt (fun x => c * x) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have hd : HasDerivAt (fun x => F (c * x)) (deriv F (c * x) * c) x :=
    d.hasDerivAt.comp x h2
  refine ⟨hd.differentiableAt, by nlinarith, ?_⟩
  rw [hd.deriv, abs_mul, abs_of_nonneg hc]
  nlinarith [abs_nonneg (deriv F (c * x))]

lemma abs_mul_exp_neg_sq_le (x : ℝ) : |x| * exp (-(x ^ 2)) ≤ 1 := by
  have h1 : |x| ≤ x ^ 2 + 1 := by
    have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [sq_nonneg (|x| - 1)]
  have h2 : x ^ 2 + 1 ≤ exp (x ^ 2) := add_one_le_exp _
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  linarith

lemma sq_mul_exp_neg_sq_le (x : ℝ) : x ^ 2 * exp (-(x ^ 2)) ≤ 1 := by
  have h2 : x ^ 2 + 1 ≤ exp (x ^ 2) := add_one_le_exp _
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  linarith

lemma hasDerivAt_gauss (x : ℝ) :
    HasDerivAt (fun x => exp (-(x ^ 2))) (exp (-(x ^ 2)) * (-(2 * x))) x := by
  have := ((hasDerivAt_pow 2 x).neg).exp
  simpa using this

lemma good_gauss : Good1 (fun x => exp (-(x ^ 2))) := by
  refine ⟨2, by norm_num, fun x _ => ⟨(hasDerivAt_gauss x).differentiableAt, ?_, ?_⟩⟩
  · rw [abs_of_pos (exp_pos _)]
    have : exp (-(x ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    linarith
  · rw [(hasDerivAt_gauss x).deriv, abs_mul, abs_of_pos (exp_pos _), abs_neg, abs_mul,
      abs_two]
    have := abs_mul_exp_neg_sq_le x
    nlinarith [exp_pos (-(x ^ 2))]

lemma good_xgauss : Good1 (fun x => x * exp (-(x ^ 2))) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * exp (-(x ^ 2)))
      (1 * exp (-(x ^ 2)) + x * (exp (-(x ^ 2)) * (-(2 * x)))) x :=
    fun x => (hasDerivAt_id x).mul (hasDerivAt_gauss x)
  refine ⟨3, by norm_num, fun x _ => ⟨(hd x).differentiableAt, ?_, ?_⟩⟩
  · rw [abs_mul, abs_of_pos (exp_pos _)]; linarith [abs_mul_exp_neg_sq_le x]
  · rw [(hd x).deriv]
    have e1 : exp (-(x ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    have e0 := exp_pos (-(x ^ 2))
    have e2 := sq_mul_exp_neg_sq_le x
    have : 1 * exp (-(x ^ 2)) + x * (exp (-(x ^ 2)) * -(2 * x)) =
        exp (-(x ^ 2)) - 2 * (x ^ 2 * exp (-(x ^ 2))) := by ring
    rw [this, abs_le]
    constructor <;> nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) e0.le]

lemma good_cos (c : ℝ) : Good1 (fun x => cos (x / c)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => cos (x / c)) (-sin (x / c) * (1 / c)) x := fun x => by
    have := ((hasDerivAt_id x).div_const c).cos
    simpa using this
  refine ⟨1 + |1 / c|, by positivity, fun x _ => ⟨(hd x).differentiableAt, ?_, ?_⟩⟩
  · linarith [abs_cos_le_one (x / c), abs_nonneg (1 / c)]
  · rw [(hd x).deriv, abs_mul, abs_neg]
    have := abs_sin_le_one (x / c)
    nlinarith [abs_nonneg (1 / c), abs_nonneg (sin (x / c))]

lemma good_sin : Good1 (fun x => sin x) := by
  refine ⟨1, zero_le_one, fun x _ => ⟨(hasDerivAt_sin x).differentiableAt, abs_sin_le_one x, ?_⟩⟩
  rw [(hasDerivAt_sin x).deriv]; exact abs_cos_le_one x

lemma Good1.of_contDiff_support {F : ℝ → ℝ} (R : ℝ) (hF : ContDiff ℝ 1 F)
    (hz : ∀ x, R < x → F =ᶠ[𝓝 x] fun _ => 0) : Good1 F := by
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := 0) (b := max R 0)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := 0) (b := max R 0)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max (max M1 M2) 0, le_max_right _ _, fun x hx => ⟨hd x, ?_, ?_⟩⟩
  · by_cases hxR : x ≤ max R 0
    · have := hM1 x ⟨hx, hxR⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h := (hz x (lt_of_le_of_lt (le_max_left R 0) (not_le.1 hxR))).self_of_nhds
      rw [h, abs_zero]; exact le_max_right _ _
  · by_cases hxR : x ≤ max R 0
    · have := hM2 x ⟨hx, hxR⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h := (hz x (lt_of_le_of_lt (le_max_left R 0) (not_le.1 hxR))).deriv_eq
      rw [h, deriv_const, abs_zero]; exact le_max_right _ _

/-! ### `Spl`: compactly supported, piecewise smooth -/

/-- Differentiable off a finite set K with |F'| ≤ C there, |F| ≤ C, and F = 0 near every |x| > R. -/
def Spl (F : ℝ → ℝ) : Prop :=
  ∃ K : Finset ℝ, ∃ C R : ℝ, 0 ≤ C ∧ (∀ x, x ∉ K → DifferentiableAt ℝ F x ∧ |deriv F x| ≤ C) ∧
    (∀ x, |F x| ≤ C) ∧ ∀ x, R < |x| → F =ᶠ[𝓝 x] fun _ => 0

lemma Spl.toPw1 {F : ℝ → ℝ} (h : Spl F) : Pw1 F := by
  obtain ⟨K, C, R, hC, h1, h2, -⟩ := h
  exact ⟨K, C, hC, fun x _ hx => ⟨(h1 x hx).1, h2 x, (h1 x hx).2⟩⟩

lemma Spl.congr {F G : ℝ → ℝ} (h : ∀ x, F x = G x) (hF : Spl F) : Spl G := by
  have : F = G := funext h
  exact this ▸ hF

lemma Spl.add {F G : ℝ → ℝ} (hF : Spl F) (hG : Spl G) : Spl (fun x => F x + G x) := by
  obtain ⟨K1, C1, R1, hC1, d1, v1, z1⟩ := hF
  obtain ⟨K2, C2, R2, hC2, d2, v2, z2⟩ := hG
  refine ⟨K1 ∪ K2, C1 + C2, max R1 R2, add_nonneg hC1 hC2, fun x hx => ?_,
    fun x => (abs_add_le _ _).trans (add_le_add (v1 x) (v2 x)), fun x hx => ?_⟩
  · simp only [Finset.mem_union, not_or] at hx
    obtain ⟨a1, b1⟩ := d1 x hx.1
    obtain ⟨a2, b2⟩ := d2 x hx.2
    refine ⟨a1.add a2, ?_⟩
    have hd : HasDerivAt (fun x => F x + G x) (deriv F x + deriv G x) x :=
      a1.hasDerivAt.add a2.hasDerivAt
    rw [hd.deriv]
    exact (abs_add_le _ _).trans (add_le_add b1 b2)
  · have e1 := z1 x (lt_of_le_of_lt (le_max_left _ _) hx)
    have e2 := z2 x (lt_of_le_of_lt (le_max_right _ _) hx)
    filter_upwards [e1, e2] with y h1 h2
    simp [h1, h2]

lemma Spl.const_mul {F : ℝ → ℝ} (c : ℝ) (hF : Spl F) : Spl (fun x => c * F x) := by
  obtain ⟨K, C, R, hC, d, v, z⟩ := hF
  refine ⟨K, |c| * C, R, by positivity, fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, b⟩ := d x hx
    refine ⟨a.const_mul c, ?_⟩
    rw [(a.hasDerivAt.const_mul c).deriv, abs_mul]
    exact mul_le_mul_of_nonneg_left b (abs_nonneg c)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (v x) (abs_nonneg c)
  · filter_upwards [z x hx] with y h
    simp [h]

lemma Spl.sub {F G : ℝ → ℝ} (hF : Spl F) (hG : Spl G) : Spl (fun x => F x - G x) :=
  (hF.add (hG.const_mul (-1))).congr fun x => by ring

lemma Spl.affine_mul {F : ℝ → ℝ} (α β : ℝ) (hF : Spl F) : Spl (fun x => (α * x + β) * F x) := by
  obtain ⟨K, C, R, hC, d, v, z⟩ := hF
  set M := |α| * max R 0 + |β| with hM
  have hM0 : 0 ≤ M := by positivity
  have haff : ∀ x, |x| ≤ R → |α * x + β| ≤ M := fun x hx => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (hx.trans (le_max_left R 0)) (abs_nonneg α)
    linarith
  refine ⟨K, (|α| + M) * C, R, by positivity, fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, b⟩ := d x hx
    have hlin : HasDerivAt (fun x => α * x + β) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).add_const β
    have hd : HasDerivAt (fun x => (α * x + β) * F x) (α * F x + (α * x + β) * deriv F x) x :=
      hlin.mul a.hasDerivAt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    by_cases hxR : |x| ≤ R
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have u1 := mul_le_mul_of_nonneg_left (v x) (abs_nonneg α)
      have u2 := mul_le_mul (haff x hxR) b (abs_nonneg _) hM0
      nlinarith
    · have e := z x (not_le.1 hxR)
      rw [e.self_of_nhds, e.deriv_eq, deriv_const]
      simp only [mul_zero, add_zero, abs_zero]
      positivity
  · show |(α * x + β) * F x| ≤ _
    by_cases hxR : |x| ≤ R
    · rw [abs_mul]
      have := mul_le_mul (haff x hxR) (v x) (abs_nonneg _) hM0
      nlinarith [abs_nonneg α, mul_nonneg (abs_nonneg α) hC]
    · rw [(z x (not_le.1 hxR)).self_of_nhds, mul_zero, abs_zero]; positivity
  · filter_upwards [z x hx] with y h
    simp [h]

end Karman.Wake.BaseBound
