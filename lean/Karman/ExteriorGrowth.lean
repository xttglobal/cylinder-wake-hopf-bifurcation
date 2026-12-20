import Karman.BaseTame2
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The exterior stream has value, first and second derivatives O(e^ξ) on the whole strip

`notes/lean/base-lip-global-spec.md`, statement 1 (the far part). A second-order analogue of the first-order
`Tame` calculus of `BaseBoundStrip`, with no seams (every exterior term is globally C²):

* `GW a f`: f is C² on the plane and, on the open strip 0 < ξ, 0 < θ < π, ‖D^n f(q)‖ ≤ C e^{aξ} for n ≤ 2.
  Closed under `add`, `mul` (exponents add), `pow`, `sum`, `ofReal`, `re`; leaves: `radial` (functions of ξ),
  `angular` (C² functions of θ, by compactness of [0, π]), `fst` (exponent 1/2), `expFst c` (exponent c).
* `Good2 F`: a one-variable C² function with value and derivatives of order ≤ 2 bounded on [0, ∞)
  (`erf`, the Gaussian, `erfc(√2 ·)`, the packet profiles (1 − rise 7 9 v)·adjusted(v), products).
* `GW.comp`: F ∘ g with `Good2 F`, g ≥ 0 and `GW a g`, a ≥ 0, is `GW (2a)` (Faà di Bruno).

Exponents: t = e^{−ξ/2} is −1/2, ξ is 1/2, y = √l θ/(2t) and v = bθ/t are 1/2, a profile of y or v is 1.
Result: `exterior_gw l : GW 1 (exterior l)` and `far_gw l : GW 1 (e^ξ sin θ + exterior l)`.
-/

noncomputable section
namespace Karman.Wake.Base
open Real Filter Set Karman.Wake.BaseBound
open scoped Topology ContDiff Nat

open private erf erfc elementary harmonic polynomialPacket adjusted raw amplitude phase
  from Karman.BaseExterior

section Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕂 : Type*} [RCLike 𝕂]

lemma pt_const (c : 𝕂) (x : E) (n : ℕ) : ‖iteratedFDeriv ℝ n (fun _ : E => c) x‖ ≤ ‖c‖ := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne h.ne', Pi.zero_apply, norm_zero]; exact norm_nonneg _

lemma pt_add {f g : E → 𝕂} (cf : ContDiff ℝ 2 f) (cg : ContDiff ℝ 2 g) (x : E) {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fun y => f y + g y) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  have e : (fun y => f y + g y) = f + g := rfl
  rw [e, iteratedFDeriv_add_apply ((cf.of_le (by exact_mod_cast hn)).contDiffAt)
    ((cg.of_le (by exact_mod_cast hn)).contDiffAt)]
  exact norm_add_le _ _

/-- The product rule at order ≤ 2, at a point: bounds A, B on the factors give 4AB. -/
lemma pt_mul {f g : E → 𝕂} (cf : ContDiff ℝ 2 f) (cg : ContDiff ℝ 2 g) (x : E) {A B : ℝ}
    (hA : ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n f x‖ ≤ A)
    (hB : ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n g x‖ ≤ B) {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 4 * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num))
  refine (norm_iteratedFDeriv_mul_le cf cg x (n := n) (by exact_mod_cast hn)).trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (n - i) g x‖ ≤ (n.choose i : ℝ) * (A * B) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hA i (hi'.trans hn))
      (hB (n - i) ((Nat.sub_le n i).trans hn)) (norm_nonneg _) hA0) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hs : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hs]
  have h4 : (2 : ℝ) ^ n ≤ 4 := by
    calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
      _ = 4 := by norm_num
  exact mul_le_mul_of_nonneg_right h4 (mul_nonneg hA0 hB0)

/-- A C² one-variable function has its derivatives of order ≤ 2 bounded on a compact set. -/
lemma bound_compact {h : ℝ → 𝕂} (hh : ContDiff ℝ 2 h) {K : Set ℝ} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n h x‖ ≤ M := by
  have hc : ∀ n : ℕ, n ≤ 2 → ∃ M, ∀ x ∈ K, ‖iteratedFDeriv ℝ n h x‖ ≤ M := fun n hn =>
    hK.exists_bound_of_continuousOn
      (hh.continuous_iteratedFDeriv (by exact_mod_cast hn)).continuousOn
  obtain ⟨M0, h0⟩ := hc 0 (by norm_num)
  obtain ⟨M1, h1⟩ := hc 1 (by norm_num)
  obtain ⟨M2, h2⟩ := hc 2 le_rfl
  refine ⟨max (max M0 M1) (max M2 0), le_max_of_le_right (le_max_right _ _), fun x hx n hn => ?_⟩
  interval_cases n
  · exact (h0 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h1 x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h2 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))

end Pointwise

/-! ## The class `GW` -/

section GWdef
variable {𝕂 : Type*} [RCLike 𝕂]

/-- C² on the plane, with value and derivatives of order ≤ 2 at most C e^{aξ} on the open strip. -/
def GW (a : ℝ) (f : ℝ × ℝ → 𝕂) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ strip, ∀ n : ℕ, n ≤ 2 →
    ‖iteratedFDeriv ℝ n f q‖ ≤ C * exp (a * q.1)

namespace GW

lemma mono {a b : ℝ} {f : ℝ × ℝ → 𝕂} (hab : a ≤ b) (h : GW a f) : GW b f := by
  obtain ⟨hf, C, hC, h⟩ := h
  refine ⟨hf, C, hC, fun q hq n hn => (h q hq n hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hq.1.le)) hC

lemma of_eq {a b : ℝ} {f : ℝ × ℝ → 𝕂} (h : a = b) (hf : GW a f) : GW b f := h ▸ hf

lemma congr {a : ℝ} {f g : ℝ × ℝ → 𝕂} (hfg : ∀ q, f q = g q) (h : GW a f) : GW a g := by
  have e : f = g := funext hfg
  exact e ▸ h

lemma zero (a : ℝ) : GW a (fun _ : ℝ × ℝ => (0 : 𝕂)) :=
  ⟨contDiff_const, 0, le_rfl, fun q _ n _ => by
    rw [zero_mul]; simpa using pt_const (0 : 𝕂) q n⟩

lemma const (c : 𝕂) : GW 0 (fun _ : ℝ × ℝ => c) :=
  ⟨contDiff_const, ‖c‖, norm_nonneg _, fun q _ n _ => by
    rw [zero_mul, exp_zero, mul_one]; exact pt_const c q n⟩

lemma add {a : ℝ} {f g : ℝ × ℝ → 𝕂} (hf : GW a f) (hg : GW a g) : GW a (fun q => f q + g q) := by
  obtain ⟨cf, C1, hC1, h1⟩ := hf
  obtain ⟨cg, C2, hC2, h2⟩ := hg
  refine ⟨cf.add cg, C1 + C2, add_nonneg hC1 hC2, fun q hq n hn => ?_⟩
  rw [add_mul]
  exact (pt_add cf cg q hn).trans (add_le_add (h1 q hq n hn) (h2 q hq n hn))

lemma mul {a b : ℝ} {f g : ℝ × ℝ → 𝕂} (hf : GW a f) (hg : GW b g) :
    GW (a + b) (fun q => f q * g q) := by
  obtain ⟨cf, C1, hC1, h1⟩ := hf
  obtain ⟨cg, C2, hC2, h2⟩ := hg
  refine ⟨cf.mul cg, 4 * (C1 * C2), by positivity, fun q hq n hn => ?_⟩
  refine (pt_mul cf cg q (h1 q hq) (h2 q hq) hn).trans (le_of_eq ?_)
  rw [add_mul, exp_add]; ring

lemma const_mul {a : ℝ} {f : ℝ × ℝ → 𝕂} (c : 𝕂) (hf : GW a f) : GW a (fun q => c * f q) :=
  ((const c).mul hf).of_eq (zero_add a)

lemma mul_const {a : ℝ} {f : ℝ × ℝ → 𝕂} (c : 𝕂) (hf : GW a f) : GW a (fun q => f q * c) :=
  (hf.mul (const c)).of_eq (add_zero a)

lemma div_const {a : ℝ} {f : ℝ × ℝ → 𝕂} (c : 𝕂) (hf : GW a f) : GW a (fun q => f q / c) :=
  (hf.mul_const c⁻¹).congr fun q => (div_eq_mul_inv _ _).symm

lemma neg {a : ℝ} {f : ℝ × ℝ → 𝕂} (hf : GW a f) : GW a (fun q => -f q) :=
  (hf.const_mul (-1)).congr fun q => by ring

lemma sub {a : ℝ} {f g : ℝ × ℝ → 𝕂} (hf : GW a f) (hg : GW a g) : GW a (fun q => f q - g q) :=
  (hf.add hg.neg).congr fun q => (sub_eq_add_neg _ _).symm

lemma pow {a : ℝ} {f : ℝ × ℝ → 𝕂} (hf : GW a f) (k : ℕ) : GW (k * a) (fun q => f q ^ k) := by
  induction k with
  | zero => exact ((const (1 : 𝕂)).congr fun q => (pow_zero (f q)).symm).of_eq (by simp)
  | succ k ih => exact ((ih.mul hf).congr fun q => (pow_succ (f q) k).symm).of_eq (by push_cast; ring)

lemma sum {ι : Type*} (s : Finset ι) {a : ℝ} {f : ι → ℝ × ℝ → 𝕂} (h : ∀ i ∈ s, GW a (f i)) :
    GW a (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (𝕂 := 𝕂) a
  | insert j s hj ih =>
    have := (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.congr fun q => (Finset.sum_insert hj).symm

lemma ite_zero {a : ℝ} {f : ℝ × ℝ → 𝕂} (P : Prop) [Decidable P] (h : ¬P → GW a f) :
    GW a (fun q => if P then 0 else f q) := by
  by_cases hP : P
  · simpa [hP] using zero (𝕂 := 𝕂) a
  · simpa [hP] using h hP

/-- A function of ξ alone, with its derivatives of order ≤ 2 at most C e^{ax} for x > 0. -/
lemma radial {h : ℝ → 𝕂} (hh : ContDiff ℝ 2 h) {a C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x : ℝ, 0 < x → ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n h x‖ ≤ C * exp (a * x)) :
    GW a (fun q : ℝ × ℝ => h q.1) := by
  have e : (fun q : ℝ × ℝ => h q.1) = h ∘ ContinuousLinearMap.fst ℝ ℝ ℝ := rfl
  rw [e]
  refine ⟨hh.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff, C, hC, fun q hq n hn => ?_⟩
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hh q (by exact_mod_cast hn)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin n, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  calc _ ≤ ‖iteratedFDeriv ℝ n h q.1‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ C * exp (a * q.1) := by rw [mul_one]; exact hb q.1 hq.1 n hn

/-- A C² function of θ alone: exponent 0, by compactness of [0, π]. -/
lemma angular {h : ℝ → 𝕂} (hh : ContDiff ℝ 2 h) : GW 0 (fun q : ℝ × ℝ => h q.2) := by
  obtain ⟨M, hM, hb⟩ := bound_compact hh (isCompact_Icc (a := (0 : ℝ)) (b := π))
  have e : (fun q : ℝ × ℝ => h q.2) = h ∘ ContinuousLinearMap.snd ℝ ℝ ℝ := rfl
  rw [e]
  refine ⟨hh.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff, M, hM, fun q hq n hn => ?_⟩
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hh q (by exact_mod_cast hn), zero_mul,
    exp_zero, mul_one]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin n, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  calc _ ≤ ‖iteratedFDeriv ℝ n h q.2‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ M := by rw [mul_one]; exact hb q.2 ⟨hq.2.1.le, hq.2.2.le⟩ n hn

lemma ofReal {a : ℝ} {f : ℝ × ℝ → ℝ} (hf : GW a f) : GW a (fun q => ((f q : ℝ) : ℂ)) := by
  obtain ⟨cf, C, hC, h⟩ := hf
  have e : (fun q => ((f q : ℝ) : ℂ)) = Complex.ofRealCLM ∘ f :=
    funext fun q => (Complex.ofRealCLM_apply (f q)).symm
  rw [e]
  refine ⟨Complex.ofRealCLM.contDiff.comp cf, C, hC, fun q hq n hn => ?_⟩
  refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
    ((cf.of_le (by exact_mod_cast hn)).contDiffAt) le_rfl).trans ?_
  rw [Complex.ofRealCLM_norm, one_mul]
  exact h q hq n hn

lemma re {a : ℝ} {f : ℝ × ℝ → ℂ} (hf : GW a f) : GW a (fun q => (f q).re) := by
  obtain ⟨cf, C, hC, h⟩ := hf
  have e : (fun q => (f q).re) = Complex.reCLM ∘ f := funext fun q => (Complex.reCLM_apply (f q)).symm
  rw [e]
  refine ⟨Complex.reCLM.contDiff.comp cf, C, hC, fun q hq n hn => ?_⟩
  refine (Complex.reCLM.norm_iteratedFDeriv_comp_left
    ((cf.of_le (by exact_mod_cast hn)).contDiffAt) le_rfl).trans ?_
  rw [Complex.reCLM_norm, one_mul]
  exact h q hq n hn

end GW
end GWdef

namespace GW

lemma expFst (c : ℝ) : GW c (fun q : ℝ × ℝ => exp (c * q.1)) := by
  refine radial (h := fun x => exp (c * x)) (by fun_prop) (C := max 1 (c ^ 2)) (by positivity)
    fun x _ n hn => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp only [iteratedDeriv_exp_const_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_pow]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  interval_cases n
  · rw [pow_zero]; exact le_max_left _ _
  · rw [pow_one]
    rcases le_total |c| 1 with h | h
    · exact h.trans (le_max_left _ _)
    · have : |c| ≤ c ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
      exact this.trans (le_max_right _ _)
  · rw [sq_abs]; exact le_max_right _ _

/-- ξ, with exponent 1/2: ξ ≤ 2 e^{ξ/2}. -/
lemma fst : GW (1 / 2) (fun q : ℝ × ℝ => q.1) := by
  refine radial (h := fun x : ℝ => x) contDiff_id (C := 2) (by norm_num) fun x hx n hn => ?_
  have he : 1 ≤ exp (1 / 2 * x) := one_le_exp (by positivity)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases n
  · rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_pos hx]
    have := add_one_le_exp (1 / 2 * x); linarith
  · rw [iteratedDeriv_one, deriv_id'', norm_one]; linarith
  · rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const, norm_zero]; positivity

lemma snd : GW 0 (fun q : ℝ × ℝ => q.2) := angular (h := fun x : ℝ => x) contDiff_id

end GW

/-! ## One-variable profiles bounded with two derivatives on [0, ∞) -/

/-- C², with value and derivatives of order ≤ 2 bounded on [0, ∞). -/
def Good2 (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n F x‖ ≤ M

namespace Good2

lemma congr {F G : ℝ → ℝ} (h : ∀ x, F x = G x) (hF : Good2 F) : Good2 G := by
  have e : F = G := funext h
  exact e ▸ hF

lemma const (c : ℝ) : Good2 (fun _ => c) :=
  ⟨contDiff_const, ‖c‖, norm_nonneg _, fun x _ n _ => pt_const c x n⟩

lemma add {F G : ℝ → ℝ} (hF : Good2 F) (hG : Good2 G) : Good2 (fun x => F x + G x) := by
  obtain ⟨cF, M1, hM1, h1⟩ := hF
  obtain ⟨cG, M2, hM2, h2⟩ := hG
  exact ⟨cF.add cG, M1 + M2, add_nonneg hM1 hM2, fun x hx n hn =>
    (pt_add cF cG x hn).trans (add_le_add (h1 x hx n hn) (h2 x hx n hn))⟩

lemma mul {F G : ℝ → ℝ} (hF : Good2 F) (hG : Good2 G) : Good2 (fun x => F x * G x) := by
  obtain ⟨cF, M1, hM1, h1⟩ := hF
  obtain ⟨cG, M2, hM2, h2⟩ := hG
  exact ⟨cF.mul cG, 4 * (M1 * M2), by positivity, fun x hx n hn =>
    pt_mul cF cG x (h1 x hx) (h2 x hx) hn⟩

lemma const_mul {F : ℝ → ℝ} (c : ℝ) (hF : Good2 F) : Good2 (fun x => c * F x) := (const c).mul hF

lemma div_const {F : ℝ → ℝ} (c : ℝ) (hF : Good2 F) : Good2 (fun x => F x / c) :=
  (hF.mul (const c⁻¹)).congr fun x => (div_eq_mul_inv _ _).symm

lemma sub {F G : ℝ → ℝ} (hF : Good2 F) (hG : Good2 G) : Good2 (fun x => F x - G x) :=
  (hF.add (hG.const_mul (-1))).congr fun x => by ring

lemma comp_mul {F : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : Good2 F) : Good2 (fun x => F (c * x)) := by
  obtain ⟨cF, M, hM, h⟩ := hF
  refine ⟨cF.comp (contDiff_const.mul contDiff_id), max 1 (c ^ 2) * M, by positivity,
    fun x hx n hn => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_comp_const_mul (cF.of_le (by exact_mod_cast hn)) c, norm_mul, norm_pow,
    Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hb := h (c * x) (mul_nonneg hc hx) n hn
  have hp : |c| ^ n ≤ max 1 (c ^ 2) := by
    interval_cases n
    · rw [pow_zero]; exact le_max_left _ _
    · rw [pow_one]
      rcases le_total |c| 1 with h1 | h1
      · exact h1.trans (le_max_left _ _)
      · have : |c| ≤ c ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
        exact this.trans (le_max_right _ _)
    · rw [sq_abs]; exact le_max_right _ _
  exact mul_le_mul hp hb (norm_nonneg _) (by positivity)

/-- From explicit first and second derivatives bounded on [0, ∞). -/
lemma of_derivs {F F1 F2 : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (h1 : ∀ x, HasDerivAt F (F1 x) x)
    (h2 : ∀ x, HasDerivAt F1 (F2 x) x) {M : ℝ} (hM : 0 ≤ M) (b0 : ∀ x, 0 ≤ x → |F x| ≤ M)
    (b1 : ∀ x, 0 ≤ x → |F1 x| ≤ M) (b2 : ∀ x, 0 ≤ x → |F2 x| ≤ M) : Good2 F := by
  have d1 : deriv F = F1 := funext fun x => (h1 x).deriv
  have d2 : deriv F1 = F2 := funext fun x => (h2 x).deriv
  refine ⟨hF, M, hM, fun x hx n hn => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  interval_cases n
  · rw [iteratedDeriv_zero]; exact b0 x hx
  · rw [iteratedDeriv_one, d1]; exact b1 x hx
  · rw [iteratedDeriv_succ, iteratedDeriv_one, d1, d2]; exact b2 x hx

/-- Zero beyond R: bounded by compactness on [0, max R 0]. -/
lemma of_support {F : ℝ → ℝ} (R : ℝ) (hF : ContDiff ℝ 2 F)
    (hz : ∀ x, R < x → F =ᶠ[𝓝 x] fun _ => 0) : Good2 F := by
  obtain ⟨M, hM, hb⟩ := bound_compact hF (isCompact_Icc (a := (0 : ℝ)) (b := max R 0))
  refine ⟨hF, M, hM, fun x hx n hn => ?_⟩
  by_cases hxR : x ≤ max R 0
  · exact hb x ⟨hx, hxR⟩ n hn
  · have h := hz x (lt_of_le_of_lt (le_max_left R 0) (not_le.1 hxR))
    rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (pt_const (0 : ℝ) x n).trans (by rw [norm_zero]; exact hM)

end Good2

lemma good2_gauss : Good2 (fun x => exp (-(x ^ 2))) := by
  have hd2 : ∀ x : ℝ, HasDerivAt (fun x => exp (-(x ^ 2)) * (-(2 * x)))
      (exp (-(x ^ 2)) * (-(2 * x)) * (-(2 * x)) + exp (-(x ^ 2)) * (-(2 * 1))) x := fun x =>
    (hasDerivAt_gauss x).mul (((hasDerivAt_id' x).const_mul 2).neg)
  refine Good2.of_derivs (by fun_prop) hasDerivAt_gauss hd2 (by norm_num : (0 : ℝ) ≤ 6)
    (fun x _ => ?_) (fun x _ => ?_) (fun x _ => ?_)
  · have e1 : exp (-(x ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    rw [abs_of_pos (exp_pos _)]; linarith
  · rw [abs_mul, abs_of_pos (exp_pos _), abs_neg, abs_mul, abs_two]
    have := abs_mul_exp_neg_sq_le x
    nlinarith [exp_pos (-(x ^ 2))]
  · have e1 : exp (-(x ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    have e0 := exp_pos (-(x ^ 2))
    have e2 := sq_mul_exp_neg_sq_le x
    have : exp (-(x ^ 2)) * (-(2 * x)) * (-(2 * x)) + exp (-(x ^ 2)) * (-(2 * 1)) =
        4 * (x ^ 2 * exp (-(x ^ 2))) - 2 * exp (-(x ^ 2)) := by ring
    rw [this, abs_le]
    constructor <;> nlinarith [mul_nonneg (sq_nonneg x) e0.le]

lemma good2_erf : Good2 erf := by
  have hpi : 0 < √π := sqrt_pos.2 pi_pos
  have hc : 0 < 2 / √π := by positivity
  have hd1 : ∀ y, HasDerivAt erf (2 / √π * exp (-(y ^ 2))) y := fun y =>
    (hasDerivAt_erfInt y).const_mul (2 / √π)
  have hd2 : ∀ y : ℝ, HasDerivAt (fun y => 2 / √π * exp (-(y ^ 2)))
      (2 / √π * (exp (-(y ^ 2)) * (-(2 * y)))) y := fun y => (hasDerivAt_gauss y).const_mul (2 / √π)
  refine Good2.of_derivs contDiff_erf hd1 hd2 (M := 2 / √π * √π + 2 / √π * 2) (by positivity)
    (fun x hx => ?_) (fun x _ => ?_) (fun x _ => ?_)
  · show |2 / √π * (∫ s in (0 : ℝ)..x, exp (-(s ^ 2)))| ≤ _
    rw [abs_mul, abs_of_pos hc]
    have := mul_le_mul_of_nonneg_left (erfInt_bound hx) hc.le
    nlinarith
  · rw [abs_mul, abs_of_pos hc, abs_of_pos (exp_pos _)]
    have : exp (-(x ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    have := mul_le_mul_of_nonneg_left this hc.le
    nlinarith [mul_pos hc hpi]
  · rw [abs_mul, abs_of_pos hc, abs_mul, abs_of_pos (exp_pos _), abs_neg, abs_mul, abs_two]
    have h1 := abs_mul_exp_neg_sq_le x
    have h2 : exp (-(x ^ 2)) * (2 * |x|) ≤ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 hc.le
    nlinarith [mul_pos hc hpi]

lemma good2_erfc : Good2 erfc := (Good2.const 1).sub good2_erf

/-! ## The exterior stream -/

namespace GW

/-- A profile of a nonnegative `GW a` function, a ≥ 0, is `GW (2a)`. -/
lemma comp {a : ℝ} {F : ℝ → ℝ} {g : ℝ × ℝ → ℝ} (hF : Good2 F) (ha : 0 ≤ a) (hg : GW a g)
    (hpos : ∀ q ∈ strip, 0 ≤ g q) : GW (2 * a) (fun q => F (g q)) := by
  obtain ⟨cF, M, hM, hF⟩ := hF
  obtain ⟨cg, C, hC, h⟩ := hg
  refine ⟨cF.comp cg, 2 * M * (max 1 C) ^ 2, by positivity, fun q hq n hn => ?_⟩
  set D := max 1 C * exp (a * q.1) with hDdef
  have he : 1 ≤ exp (a * q.1) := one_le_exp (mul_nonneg ha hq.1.le)
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) he
  have hCD : C * exp (a * q.1) ≤ D := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  have key := norm_iteratedFDeriv_comp_le cF cg (n := n) (by exact_mod_cast hn) q (C := M) (D := D)
    (fun i hi => hF (g q) (hpos q hq) i (hi.trans hn))
    (fun i h1 h2 => by
      calc ‖iteratedFDeriv ℝ i g q‖ ≤ C * exp (a * q.1) := h q hq i (h2.trans hn)
        _ ≤ D := hCD
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ i := pow_le_pow_right₀ hD1 h1)
  have e : (fun q => F (g q)) = F ∘ g := rfl
  rw [e]
  refine key.trans ?_
  have hf : ((n ! : ℕ) : ℝ) ≤ 2 := by
    interval_cases n <;> norm_num [Nat.factorial]
  have hDn : D ^ n ≤ D ^ 2 := pow_le_pow_right₀ hD1 hn
  have hD2 : D ^ 2 = (max 1 C) ^ 2 * exp (2 * a * q.1) := by
    have : exp (2 * a * q.1) = exp (a * q.1) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, hDdef]; ring
  have hnM : ((n ! : ℕ) : ℝ) * M ≤ 2 * M := mul_le_mul_of_nonneg_right hf hM
  calc ((n ! : ℕ) : ℝ) * M * D ^ n ≤ 2 * M * D ^ 2 :=
        mul_le_mul hnM hDn (by positivity) (by positivity)
    _ = 2 * M * (max 1 C) ^ 2 * exp (2 * a * q.1) := by rw [hD2]; ring

end GW

lemma gw_t : GW (-1 / 2) (fun q : ℝ × ℝ => exp (-q.1 / 2)) :=
  (GW.expFst (-1 / 2)).congr fun q => by congr 1; ring

lemma gw_y (l : ℝ) : GW (1 / 2) (fun q : ℝ × ℝ => √l * q.2 / (2 * exp (-q.1 / 2))) := by
  have : GW (1 / 2) (fun q : ℝ × ℝ => √l / 2 * q.2 * exp (1 / 2 * q.1)) :=
    GW.of_eq (by norm_num) ((GW.snd.const_mul (√l / 2)).mul (GW.expFst (1 / 2)))
  refine GW.congr (fun q => ?_) this
  have : exp (1 / 2 * q.1) = (exp (-q.1 / 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [this]
  field_simp

lemma gw_elementary (l : ℝ) :
    GW 1 (fun q : ℝ × ℝ => elementary l q.1 q.2 (exp (-q.1 / 2))) := by
  have g0 : Good2 (fun y => -flux l * erfc y / (2 * l)) :=
    (good2_erfc.const_mul (-flux l)).div_const _
  have g1 : Good2 (fun y => amplitude l * (√(π / 2) * erfc (√2 * y) +
      √π / 2 * exp (-(y ^ 2)) * erf y)) :=
    ((((good2_erfc.comp_mul (sqrt_nonneg 2)).const_mul _).add
      ((good2_gauss.const_mul _).mul good2_erf))).const_mul _
  have hy := gw_y l
  have hpos := tame_y_nonneg l
  have T0 := (GW.comp g0 (by norm_num) hy hpos).of_eq (by norm_num : 2 * (1 / 2 : ℝ) = 1)
  have T1 := GW.comp g1 (by norm_num) hy hpos
  have Tg := GW.comp good2_gauss (by norm_num) hy hpos
  have T2 : GW (1 / 2 + 2 * (1 / 2)) (fun q : ℝ × ℝ => slope l * (√l * q.2 / (2 * exp (-q.1 / 2))) *
      exp (-((√l * q.2 / (2 * exp (-q.1 / 2))) ^ 2))) := (hy.const_mul (slope l)).mul Tg
  have hc : GW 0 (fun q : ℝ × ℝ => 1 - rise (π / 4) (π / 2) q.2) :=
    GW.angular (h := fun θ => 1 - rise (π / 4) (π / 2) θ)
      (contDiff_const.sub (contDiff_rise (by linarith [pi_pos])))
  have A1 := (gw_t.mul T1).mono (show (-1 / 2 : ℝ) + 2 * (1 / 2) ≤ 1 by norm_num)
  have A2 := (((gw_t.pow 2).mul GW.fst).mul T2).mono
    (show ((2 : ℕ) : ℝ) * (-1 / 2) + 1 / 2 + (1 / 2 + 2 * (1 / 2)) ≤ 1 by norm_num)
  have hsum := (T0.add A1).add A2
  exact ((GW.of_eq (zero_add _) (hc.mul hsum))).congr fun q => rfl

lemma polyContDiff2 (p : Polynomial ℝ) : ContDiff ℝ 2 (fun x => p.eval x) := by
  have : (fun x => p.eval x) = fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i :=
    funext fun x => Polynomial.eval_eq_sum_range x
  rw [this]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

lemma contDiff_adjusted2 (l : ℝ) (j k : ℕ) : ContDiff ℝ 2 (fun v => adjusted l v j k) := by
  unfold adjusted raw
  dsimp only
  by_cases hj : j ≤ 6
  · simp only [hj, if_true]
    refine ContDiff.add (ContDiff.sum fun n _ => contDiff_const.mul
      ((polyContDiff2 _).comp (by fun_prop))) (by fun_prop)
  · simp only [hj, if_false]
    fun_prop

/-- (1 − rise 7 9 v)·adjusted(v): C², zero for v > 9. -/
lemma good2_packet (l : ℝ) (j k : ℕ) : Good2 (fun v => (1 - rise 7 9 v) * adjusted l v j k) := by
  refine Good2.of_support 9 ((contDiff_const.sub (contDiff_rise (by norm_num))).mul
    (contDiff_adjusted2 l j k)) fun x hx => ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [rise_high (by linarith) hy.le, sub_self, zero_mul]

open private b from Karman.BaseExterior in
lemma gw_v : GW (1 / 2) (fun q : ℝ × ℝ => b * q.2 / exp (-q.1 / 2)) := by
  have : GW (1 / 2) (fun q : ℝ × ℝ => b * q.2 * exp (1 / 2 * q.1)) :=
    GW.of_eq (by norm_num) ((GW.snd.const_mul b).mul (GW.expFst (1 / 2)))
  refine GW.congr (fun q => ?_) this
  have : exp (1 / 2 * q.1) = (exp (-q.1 / 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [this, ← div_eq_mul_inv]

open private b from Karman.BaseExterior in
lemma gw_packet (l : ℝ) :
    GW 1 (fun q : ℝ × ℝ => polynomialPacket l q.1 q.2 (exp (-q.1 / 2))) := by
  have key : GW 1 (fun q : ℝ × ℝ => ∑ j ∈ Finset.Ico (2 : ℕ) 9,
      ∑ k ∈ Finset.range ((if j ≤ 6 then j / 2 else (j - 2) / 2) + 1),
        exp (-q.1 / 2) ^ j * (if j = 2 ∧ k = 1 then 0 else
          q.1 ^ k * ((1 - rise 7 9 (b * q.2 / exp (-q.1 / 2))) *
            adjusted l (b * q.2 / exp (-q.1 / 2)) j k))) := by
    refine GW.sum _ fun j _ => GW.sum _ fun k hk => ?_
    have hk' : 2 * k ≤ j := by
      rw [Finset.mem_range] at hk
      split_ifs at hk <;> omega
    have hkr : (k : ℝ) ≤ j / 2 := by
      have : ((2 * k : ℕ) : ℝ) ≤ j := by exact_mod_cast hk'
      push_cast at this; linarith
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine GW.mono ?_ ((gw_t.pow j).mul (GW.ite_zero _ fun _ =>
      (GW.fst.pow k).mul (GW.comp (good2_packet l j k) (by norm_num) gw_v tame_v_nonneg)))
    linarith
  refine key.congr fun q => ?_
  unfold polynomialPacket
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

lemma gw_harmonic (l : ℝ) :
    GW 1 (fun q : ℝ × ℝ => harmonic l q.1 q.2 (exp (-q.1 / 2))) := by
  have hof : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hexp : ContDiff ℝ 2 Complex.exp := Complex.contDiff_exp
  have h0 : GW 1 (fun q : ℝ × ℝ => flux l * (1 - q.2 / π) / (2 * l)) :=
    (GW.angular (h := fun θ => flux l * (1 - θ / π) / (2 * l)) (by fun_prop)).mono zero_le_one
  have h1 : GW 1 (fun q : ℝ × ℝ => exp (-q.1 / 2) * (-amplitude l * √(π / 2) * cos (q.2 / 2))) :=
    (gw_t.mul (GW.angular (h := fun θ => -amplitude l * √(π / 2) * cos (θ / 2)) (by fun_prop))).mono
      (by norm_num)
  have hz : GW (1 / 2) (fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) :=
    GW.fst.ofReal.add (((GW.snd.sub (GW.const π)).ofReal.const_mul Complex.I).mono (by norm_num))
  have h2 : GW 1 (fun q : ℝ × ℝ => ∑ j ∈ Finset.Ico (2 : ℕ) 7,
      exp (-q.1 / 2) ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
        potential l j m * (Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2) * phase j *
          (((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) ^ m).re) := by
    refine GW.sum _ fun j _ => ?_
    have hrot : GW 0 (fun q : ℝ × ℝ => Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2)) :=
      GW.angular (h := fun θ : ℝ => Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ) / 2)) (by fun_prop)
    have hin : GW ((j : ℝ) / 2) (fun q : ℝ × ℝ => ∑ m ∈ Finset.range (j / 2 + 1),
        potential l j m * (Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2) * phase j *
          (((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) ^ m).re) := by
      refine GW.sum _ fun m hm => ?_
      have hm' : (m : ℝ) ≤ j / 2 := by
        rw [Finset.mem_range] at hm
        have : 2 * m ≤ j := by omega
        have : ((2 * m : ℕ) : ℝ) ≤ j := by exact_mod_cast this
        push_cast at this; linarith
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact ((((hrot.mul (GW.const (phase j))).mul (hz.pow m)).re.const_mul _)).mono
        (by linarith)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact ((gw_t.pow j).mul hin).mono (by linarith)
  exact ((h0.add h1).add h2).congr fun q => rfl

/-- **The exterior stream is `GW 1`.** -/
theorem exterior_gw (l : ℝ) : GW 1 (fun q : ℝ × ℝ => exterior l q.1 q.2) :=
  (((gw_harmonic l).add (gw_elementary l)).add (gw_packet l)).congr fun q => rfl

/-- **The far stream e^ξ sin θ + exterior is `GW 1`.** -/
theorem far_gw (l : ℝ) :
    GW 1 (fun q : ℝ × ℝ => Real.exp q.1 * Real.sin q.2 + exterior l q.1 q.2) := by
  have hs : GW 1 (fun q : ℝ × ℝ => Real.exp q.1 * Real.sin q.2) :=
    (((GW.expFst 1).mul (GW.angular (h := Real.sin) Real.contDiff_sin)).of_eq (add_zero 1)).congr
      fun q => by rw [one_mul]
  exact hs.add (exterior_gw l)

end Karman.Wake.Base

#print axioms Karman.Wake.Base.exterior_gw
#print axioms Karman.Wake.Base.far_gw
