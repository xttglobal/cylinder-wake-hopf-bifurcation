import Karman.MatchedC1

/-! # The matched polar stream vanishes on both axis rays

`notes/lean/matched-axis-done.md`. The Cartesian stream `baseStream` folds `matched l ξ θ` oddly across the first
axis; its gradient is continuous across y = 0 only if `matched` vanishes at θ = 0 and θ = π.

* `matched_axis_zero`: matched l ξ 0 = 0 for every l and ξ, given the angular knot data.
* `matched_axis_pi`: matched l ξ π = 0 for every l and ξ, given the angular knot data and the further data fact
  `AxisKnotData` (1 ≤ bx 167; checked exactly by `notes/lean/knots_check.py`): the polynomial packet of the
  exterior stream is cut off at θ = π only for ξ ≥ 2 log(9/(12π/5)) ≈ 0.354, and the blend switches the exterior
  on only for ξ > bx 167.

The interior: each folded angular basis function vanishes at θ = 0 and θ = π. The core is the reflection of
Cox–de Boor functions about a symmetric stretch of the knot vector (`basis_reflect`), valid off the knots, and
continuity (`reflected_c1`) at the knot itself.
-/

noncomputable section
namespace Karman.Wake.Base
open Real Filter Set
open scoped Topology

open private basis radialKnot reflectedKnot angularBasis from Karman.BaseFlow

/-- **Data hypothesis (BLOCKED: data fact).** The blend into the exterior stream starts at ξ = bx 167 ≥ 1. -/
def AxisKnotData : Prop := 1 ≤ bx 167

/-! ## Cox–de Boor functions on a general knot vector -/

lemma knot_mono (t : ℕ → ℝ) (N : ℕ) (hlt : ∀ p, p < N → t p < t (p + 1)) :
    ∀ p q, p ≤ q → q ≤ N → t p ≤ t q := by
  intro p q hpq hq
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q _ ih => exact (ih (by omega)).trans (hlt q (by omega)).le

lemma basis_zero_loc (t : ℕ → ℝ) (N : ℕ) (hmono : ∀ p q, p ≤ q → q ≤ N → t p ≤ t q) {a : ℕ} {x : ℝ}
    (h1 : t a < x) (h2 : x < t (a + 1)) (k : ℕ) (hk : k + 1 ≤ N) (ha : a + 1 ≤ N) :
    basis t x 0 k = if k = a then 1 else 0 := by
  rw [basis_zero]
  by_cases hka : k = a
  · subst hka
    rw [if_pos ⟨h1.le, h2⟩, if_pos rfl]
  · rw [if_neg hka, if_neg]
    rintro ⟨h3, h4⟩
    rcases Nat.lt_or_gt_of_ne hka with h | h
    · have := hmono (k + 1) a (by omega) (by omega)
      linarith
    · have := hmono (a + 1) k (by omega) (by omega)
      linarith

lemma basis_vanish_left (t : ℕ → ℝ) (N : ℕ) (hlt : ∀ p, p < N → t p < t (p + 1)) {x : ℝ} :
    ∀ d m, x < t m → m + d + 1 ≤ N → basis t x d m = 0 := by
  intro d
  induction d with
  | zero =>
    intro m hm _
    rw [basis_zero, if_neg]
    rintro ⟨h, -⟩
    linarith
  | succ d ih =>
    intro m hm hN
    rw [basis_succ, ih m hm (by omega), ih (m + 1) (hm.trans (hlt m (by omega))) (by omega)]
    ring

lemma basis_vanish_right (t : ℕ → ℝ) (N : ℕ) (hmono : ∀ p q, p ≤ q → q ≤ N → t p ≤ t q) {x : ℝ} :
    ∀ d m, t (m + d + 1) ≤ x → m + d + 1 ≤ N → basis t x d m = 0 := by
  intro d
  induction d with
  | zero =>
    intro m hm _
    rw [add_zero] at hm
    rw [basis_zero, if_neg]
    rintro ⟨-, h⟩
    linarith
  | succ d ih =>
    intro m hm hN
    have h1 : t (m + d + 1) ≤ x := (hmono _ _ (by omega) hN).trans hm
    have h2 : t (m + 1 + d + 1) ≤ x := by
      rw [show m + 1 + d + 1 = m + (d + 1) + 1 by omega]
      exact hm
    rw [basis_succ, ih m h1 (by omega), ih (m + 1) h2 (by omega)]
    ring

lemma basis_vanish_le (t : ℕ → ℝ) (N : ℕ) (hlt : ∀ p, p < N → t p < t (p + 1)) {x : ℝ} {d m : ℕ}
    (hm : x ≤ t m) (hN : m + d + 2 ≤ N) : basis t x (d + 1) m = 0 := by
  rcases hm.lt_or_eq with h | h
  · exact basis_vanish_left t N hlt (d + 1) m h (by omega)
  · rw [basis_succ, h, sub_self, zero_div, zero_mul, zero_add,
      basis_vanish_left t N hlt d (m + 1) (hlt m (by omega)) (by omega), mul_zero]

/-- **Reflection of Cox–de Boor functions.** If the knots satisfy t p + t q = c for p + q = S (p, q ≥ L), and the
degree-0 functions at c − u and u correspond, then so do those of every degree. -/
lemma basis_reflect (t : ℕ → ℝ) (L S : ℕ) (c u : ℝ)
    (hsym : ∀ p q, L ≤ p → L ≤ q → p + q = S → t p + t q = c)
    (h0 : ∀ k k', L ≤ k → L ≤ k' → k + k' + 1 = S → basis t (c - u) 0 k = basis t u 0 k') :
    ∀ d k k', L ≤ k → L ≤ k' → k + k' + d + 1 = S → basis t (c - u) d k = basis t u d k' := by
  intro d
  induction d with
  | zero =>
    intro k k' hk hk' h
    exact h0 k k' hk hk' (by omega)
  | succ d ih =>
    intro k k' hk hk' h
    rw [basis_succ, basis_succ, ih k (k' + 1) hk (by omega) (by omega),
      ih (k + 1) k' (by omega) hk' (by omega)]
    have e1 := hsym k' (k + d + 2) hk' (by omega) (by omega)
    have e2 := hsym (k' + d + 1) (k + 1) (by omega) (by omega) (by omega)
    have e3 := hsym (k' + d + 2) k (by omega) hk (by omega)
    have e4 := hsym (k' + 1) (k + d + 1) (by omega) (by omega) (by omega)
    rw [show t k' = c - t (k + d + 2) by linarith, show t (k' + d + 1) = c - t (k + 1) by linarith,
      show t (k' + d + 2) = c - t k by linarith, show t (k' + 1) = c - t (k + d + 1) by linarith]
    have d1 : c - t (k + 1) - (c - t (k + d + 2)) = t (k + d + 2) - t (k + 1) := by ring
    have d2 : c - t k - (c - t (k + d + 1)) = t (k + d + 1) - t k := by ring
    rw [d1, d2]
    ring

lemma eq_at_end {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a c p : ℝ} (hac : a < c)
    (hp : p = a ∨ p = c) (h : ∀ x, a < x → x < c → f x = g x) : f p = g p := by
  have hE : EqOn f g (closure (Ioo a c)) := Set.EqOn.closure (fun x hx => h x hx.1 hx.2) hf hg
  rw [closure_Ioo hac.ne] at hE
  exact hE (by rcases hp with rfl | rfl <;> simp [hac.le])

/-! ## The reflected angular knot vector -/

lemma refl_sym_low {i : ℕ} (hA : AngularKnotsData i) (p q : ℕ) (h : p + q = 24) :
    reflectedKnot i p + reflectedKnot i q = 0 := by
  obtain ⟨hn, h0, -, -⟩ := hA
  rw [reflected_eq, reflected_eq]
  rcases (show p < 12 ∨ p = 12 ∨ q < 12 by omega) with hp | hp | hq
  · rw [if_pos hp, if_neg (show ¬ q < 12 by omega), if_pos (show q ≤ spans i + 12 by omega),
      show q - 12 = 12 - p by omega]
    ring
  · have hq : q = 12 := by omega
    subst hp hq
    simp [h0]
  · rw [if_pos hq, if_neg (show ¬ p < 12 by omega), if_pos (show p ≤ spans i + 12 by omega),
      show p - 12 = 12 - q by omega]
    ring

lemma refl_sym_high {i : ℕ} (hA : AngularKnotsData i) (p q : ℕ) (hp : spans i ≤ p) (hq : spans i ≤ q)
    (h : p + q = 2 * spans i + 24) : reflectedKnot i p + reflectedKnot i q = 22 := by
  obtain ⟨hn, -, h11, -⟩ := hA
  rw [reflected_eq, reflected_eq, if_neg (show ¬ p < 12 by omega), if_neg (show ¬ q < 12 by omega)]
  rcases (show p < spans i + 12 ∨ p = spans i + 12 ∨ q < spans i + 12 by omega) with h1 | h1 | h1
  · rw [if_pos (show p ≤ spans i + 12 by omega), if_neg (show ¬ q ≤ spans i + 12 by omega),
      show 2 * spans i + 12 - q = p - 12 by omega]
    ring
  · have h2 : q = spans i + 12 := by omega
    rw [h1, h2, if_pos le_rfl, show spans i + 12 - 12 = spans i by omega, h11]
    norm_num
  · rw [if_neg (show ¬ p ≤ spans i + 12 by omega), if_pos (show q ≤ spans i + 12 by omega),
      show 2 * spans i + 12 - p = q - 12 by omega]
    ring

lemma deg0_low {i : ℕ} (hA : AngularKnotsData i) {u : ℝ} (hu1 : reflectedKnot i 12 < u)
    (hu2 : u < reflectedKnot i 13) :
    ∀ k k', 0 ≤ k → 0 ≤ k' → k + k' + 1 = 24 →
      basis (reflectedKnot i) (0 - u) 0 k = basis (reflectedKnot i) u 0 k' := by
  intro k k' _ _ h
  have hn := hA.1
  have hlt : ∀ p, p < spans i + 24 → reflectedKnot i p < reflectedKnot i (p + 1) :=
    fun p hp => reflected_lt hA hp
  have hmono := knot_mono _ _ hlt
  have s1 := refl_sym_low hA 12 12 rfl
  have s2 := refl_sym_low hA 11 13 rfl
  rw [basis_zero_loc _ (spans i + 24) hmono (a := 11) (by linarith)
      (by show 0 - u < reflectedKnot i 12; linarith) k
      (by omega) (by omega),
    basis_zero_loc _ (spans i + 24) hmono (a := 12) hu1 hu2 k' (by omega) (by omega)]
  rcases eq_or_ne k 11 with hk | hk
  · rw [if_pos hk, if_pos (by omega)]
  · rw [if_neg hk, if_neg (by omega)]

lemma deg0_high {i : ℕ} (hA : AngularKnotsData i) {u : ℝ} (hu1 : reflectedKnot i (spans i + 11) < u)
    (hu2 : u < reflectedKnot i (spans i + 12)) :
    ∀ k k', spans i ≤ k → spans i ≤ k' → k + k' + 1 = 2 * spans i + 24 →
      basis (reflectedKnot i) (22 - u) 0 k = basis (reflectedKnot i) u 0 k' := by
  intro k k' hk hk' h
  have hn := hA.1
  have hlt : ∀ p, p < spans i + 24 → reflectedKnot i p < reflectedKnot i (p + 1) :=
    fun p hp => reflected_lt hA hp
  have hmono := knot_mono _ _ hlt
  have s1 := refl_sym_high hA (spans i + 12) (spans i + 12) (by omega) (by omega) (by omega)
  have s2 := refl_sym_high hA (spans i + 11) (spans i + 13) (by omega) (by omega) (by omega)
  have e1 : reflectedKnot i (spans i + 12) < 22 - u := by linarith
  have e2 : 22 - u < reflectedKnot i (spans i + 12 + 1) := by
    rw [show spans i + 12 + 1 = spans i + 13 by omega]
    linarith
  have e3 : u < reflectedKnot i (spans i + 11 + 1) := by
    rw [show spans i + 11 + 1 = spans i + 12 by omega]
    exact hu2
  rw [basis_zero_loc _ (spans i + 24) hmono e1 e2 k (by omega) (by omega),
    basis_zero_loc _ (spans i + 24) hmono hu1 e3 k' (by omega) (by omega)]
  rcases eq_or_ne k (spans i + 12) with hk2 | hk2
  · rw [if_pos hk2, if_pos (by omega)]
  · rw [if_neg hk2, if_neg (by omega)]

/-! ## The folded angular basis at θ = 0 and θ = π -/

lemma angularBasis_at_zero {i : ℕ} (hA : AngularKnotsData i) {j : ℕ} (hj : j < spans i) :
    angularBasis i j 0 = 0 := by
  have hn := hA.1
  have hlt : ∀ p, p < spans i + 24 → reflectedKnot i p < reflectedKnot i (p + 1) :=
    fun p hp => reflected_lt hA hp
  have hmono := knot_mono _ _ hlt
  have h12 : reflectedKnot i 12 = 0 := by
    have := refl_sym_low hA 12 12 rfl
    linarith
  have hc : ∀ m, m ≤ spans i + 11 → Continuous (fun u => basis (reflectedKnot i) u 12 m) :=
    fun m hm => (reflected_c1 hA hm).continuous
  have hle : ∀ m, 12 ≤ m → m + 13 ≤ spans i + 24 → basis (reflectedKnot i) 0 12 m = 0 := by
    intro m hm hN
    have h0m : (0 : ℝ) ≤ reflectedKnot i m := by
      rw [← h12]
      exact hmono 12 m hm (by omega)
    exact basis_vanish_le (reflectedKnot i) _ hlt (d := 11) h0m (by omega)
  unfold angularBasis
  dsimp only
  simp only [mul_zero, zero_div]
  by_cases h1 : j < 6
  · rw [if_pos h1]
    have h13 : 0 < reflectedKnot i 13 := by
      rw [← h12]
      exact hlt 12 (by omega)
    have key := eq_at_end
      (f := fun u => basis (reflectedKnot i) u 12 j - basis (reflectedKnot i) u 12 (11 - j))
      (g := fun u => basis (reflectedKnot i) u 12 j - basis (reflectedKnot i) (0 - u) 12 j)
      ((hc j (by omega)).sub (hc _ (by omega)))
      ((hc j (by omega)).sub ((hc j (by omega)).comp (continuous_const.sub continuous_id)))
      h13 (Or.inl rfl) (fun u hu1 hu2 => by
        have hr := basis_reflect (reflectedKnot i) 0 24 0 u (fun p q _ _ h => refl_sym_low hA p q h)
          (deg0_low hA (by rw [h12]; exact hu1) hu2) 12 j (11 - j) (by omega) (by omega) (by omega)
        simp only [hr])
    simp only [sub_self] at key
    exact key
  · rw [if_neg h1]
    split_ifs with h2
    · exact hle (j + 6) (by omega) (by omega)
    · rw [hle (j + 6) (by omega) (by omega), hle (2 * spans i + 5 - j) (by omega) (by omega), sub_zero]

lemma angularBasis_at_pi {i : ℕ} (hA : AngularKnotsData i) {j : ℕ} (hj : j < spans i) :
    angularBasis i j π = 0 := by
  have hn := hA.1
  have hlt : ∀ p, p < spans i + 24 → reflectedKnot i p < reflectedKnot i (p + 1) :=
    fun p hp => reflected_lt hA hp
  have hmono := knot_mono _ _ hlt
  have hT : reflectedKnot i (spans i + 12) = 11 := by
    have := refl_sym_high hA (spans i + 12) (spans i + 12) (by omega) (by omega) (by omega)
    linarith
  have hc : ∀ m, m ≤ spans i + 11 → Continuous (fun u => basis (reflectedKnot i) u 12 m) :=
    fun m hm => (reflected_c1 hA hm).continuous
  have hri : ∀ m, m + 13 ≤ spans i + 12 → basis (reflectedKnot i) 11 12 m = 0 := by
    intro m hm
    have hk : reflectedKnot i (m + 12 + 1) ≤ 11 := by
      rw [← hT]
      exact hmono _ _ (by omega) (by omega)
    exact basis_vanish_right _ (spans i + 24) hmono 12 m hk (by omega)
  unfold angularBasis
  dsimp only
  rw [show 11 * π / π = (11 : ℝ) by rw [mul_div_assoc, div_self pi_ne_zero, mul_one]]
  split_ifs with h1 h2
  · rw [hri j (by omega), hri (11 - j) (by omega), sub_zero]
  · exact hri (j + 6) (by omega)
  · have h11 : reflectedKnot i (spans i + 11) < 11 := by
      rw [← hT]
      exact hlt _ (by omega)
    have key := eq_at_end
      (f := fun u => basis (reflectedKnot i) u 12 (j + 6) -
        basis (reflectedKnot i) u 12 (2 * spans i + 5 - j))
      (g := fun u => basis (reflectedKnot i) u 12 (j + 6) - basis (reflectedKnot i) (22 - u) 12 (j + 6))
      ((hc _ (by omega)).sub (hc _ (by omega)))
      ((hc _ (by omega)).sub ((hc _ (by omega)).comp (continuous_const.sub continuous_id)))
      h11 (Or.inr rfl) (fun u hu1 hu2 => by
        have hr := basis_reflect (reflectedKnot i) (spans i) (2 * spans i + 24) 22 u
          (fun p q hp hq h => refl_sym_high hA p q hp hq h)
          (deg0_high hA hu1 (by rw [hT]; exact hu2)) 12 (j + 6) (2 * spans i + 5 - j)
          (by omega) (by omega) (by omega)
        simp only [hr])
    have e : (22 : ℝ) - 11 = 11 := by norm_num
    simp only [e, sub_self] at key
    exact key

end Karman.Wake.Base

/-! ## The exterior stream at θ = 0

In a namespace outside `Karman.Wake`, so that the opened private `axis` of `BaseExterior` is not shadowed by
`Karman.Wake.axis` (as in `BaseComplex`). -/

namespace Karman.MatchedAxisExt
open Real Karman.Wake.Base

open private erf erfc elementary harmonic polynomialPacket adjusted raw amplitude phase axis axisSecond
  from Karman.BaseExterior

/-- The body of the private `harmonic` (the bare name is ambiguous with `_root_.harmonic` inside `simp`). -/
lemma harmonic_unfold' (l ξ θ t : ℝ) : harmonic l ξ θ t =
    (let z : ℂ := (ξ : ℂ) + Complex.I * ((θ - π : ℝ) : ℂ)
    let h₀ := flux l * (1 - θ / π) / (2 * l)
    let h₁ := -amplitude l * √(π / 2) * Real.cos (θ / 2)
    h₀ + t * h₁ + ∑ j ∈ Finset.Ico (2 : ℕ) 7,
      let rot := Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ) / 2)
      t ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
        potential l j m * (rot * phase j * z ^ m).re) := rfl


lemma erf_zero' : erf 0 = 0 := by
  simp [erf]

lemma elementary_at_zero (l ξ t : ℝ) :
    elementary l ξ 0 t = -flux l / (2 * l) + t * (amplitude l * √(π / 2)) := by
  have hr : rise (π / 4) (π / 2) 0 = 0 := rise_low (by positivity)
  have h2 : (0 : ℝ) ^ 2 = 0 := by norm_num
  simp only [elementary, erfc, mul_zero, zero_div, erf_zero', hr, sub_zero, h2, neg_zero,
    Real.exp_zero, mul_one, add_zero]
  ring

lemma axis_two_one (l : ℝ) : axis l 2 1 = 0 := by
  simp only [axis]
  rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num),
    show Finset.Ico 1 (2 / 2 + 1) = {1} by ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
    Finset.sum_singleton]
  simp [phase]

lemma axis_high (l : ℝ) {j : ℕ} (k : ℕ) (hj : 6 < j) : axis l j k = 0 := by
  simp only [axis]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma adjusted_at_zero (l : ℝ) (j k : ℕ) : adjusted l 0 j k = -axis l j k := by
  have hw : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (2 * (0 : ℝ) / 9 - 1) = (-1 : ℝ) ^ n := by
    intro n
    rw [show 2 * (0 : ℝ) / 9 - 1 = -1 by norm_num, Polynomial.Chebyshev.T_eval_neg_one]
    simp
  simp only [adjusted, hw]
  norm_num

/-- The harmonic terms of order j at θ = 0, expanded by the binomial theorem. -/
lemma harm_binom (l ξ : ℝ) {j : ℕ} (hj2 : 2 ≤ j) (hj6 : j ≤ 6) :
    ∑ m ∈ Finset.range (j / 2 + 1),
      potential l j m * (phase j * ((ξ : ℂ) + Complex.I * (((0 : ℝ) - π : ℝ) : ℂ)) ^ m).re =
    ∑ k ∈ Finset.range (j / 2 + 1), ξ ^ k * axis l j k := by
  have hy : Complex.I * (((0 : ℝ) - π : ℝ) : ℂ) = -Complex.I * (π : ℂ) := by
    push_cast
    ring
  rw [hy]
  have hax : ∀ k, axis l j k = ∑ m ∈ Finset.Ico k (j / 2 + 1),
      potential l j m * (Nat.choose m k : ℝ) * (phase j * (-Complex.I * (π : ℂ)) ^ (m - k)).re := by
    intro k
    simp only [axis]
    rw [if_neg (by omega), if_neg (by omega), if_pos hj6]
  have hL : ∀ m, potential l j m * (phase j * ((ξ : ℂ) + -Complex.I * (π : ℂ)) ^ m).re =
      ∑ k ∈ Finset.Ico 0 (m + 1), ξ ^ k * (potential l j m * (Nat.choose m k : ℝ) *
        (phase j * (-Complex.I * (π : ℂ)) ^ (m - k)).re) := by
    intro m
    rw [add_pow, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : phase j * ((ξ : ℂ) ^ k * (-Complex.I * (π : ℂ)) ^ (m - k) * (Nat.choose m k : ℂ)) =
        ((ξ ^ k * (Nat.choose m k : ℝ) : ℝ) : ℂ) * (phase j * (-Complex.I * (π : ℂ)) ^ (m - k)) := by
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul]
    ring
  rw [Finset.sum_congr rfl fun m _ => hL m]
  simp_rw [hax, Finset.mul_sum]
  rw [Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm]

lemma harmonic_at_zero (l ξ t : ℝ) : harmonic l ξ 0 t =
    flux l / (2 * l) + t * (-amplitude l * √(π / 2)) +
      ∑ j ∈ Finset.Ico (2 : ℕ) 7, t ^ j * ∑ k ∈ Finset.range (j / 2 + 1), ξ ^ k * axis l j k := by
  have hrot : ∀ j : ℕ, Complex.exp (-Complex.I * (j : ℂ) * ((0 : ℝ) : ℂ) / 2) = 1 := by
    intro j
    simp
  simp only [harmonic_unfold', hrot, one_mul]
  have e1 : ∀ j ∈ Finset.Ico (2 : ℕ) 7, t ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
      potential l j m * (phase j * ((ξ : ℂ) + Complex.I * (((0 : ℝ) - π : ℝ) : ℂ)) ^ m).re =
      t ^ j * ∑ k ∈ Finset.range (j / 2 + 1), ξ ^ k * axis l j k := fun j hj => by
    rw [harm_binom l ξ (Finset.mem_Ico.1 hj).1 (by have := (Finset.mem_Ico.1 hj).2; omega)]
  rw [Finset.sum_congr rfl e1]
  simp

lemma packet_at_zero (l ξ t : ℝ) : polynomialPacket l ξ 0 t =
    -∑ j ∈ Finset.Ico (2 : ℕ) 9, t ^ j *
      ∑ k ∈ Finset.range ((if j ≤ 6 then j / 2 else (j - 2) / 2) + 1), ξ ^ k * axis l j k := by
  simp only [polynomialPacket, mul_zero, zero_div]
  rw [rise_low (by norm_num : (0 : ℝ) ≤ 7), sub_zero, one_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [adjusted_at_zero]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [axis_two_one]
    ring
  · ring

/-- **The exterior stream vanishes on the ray θ = 0.** -/
lemma exterior_at_zero (l ξ : ℝ) : exterior l ξ 0 = 0 := by
  simp only [exterior]
  rw [harmonic_at_zero, elementary_at_zero, packet_at_zero]
  have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Ico (2 : ℕ) 9, f j = ∑ j ∈ Finset.Ico (2 : ℕ) 7, f j + f 7 + f 8 := by
    intro f
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hsplit]
  have hS : ∑ j ∈ Finset.Ico (2 : ℕ) 7, exp (-ξ / 2) ^ j *
      ∑ k ∈ Finset.range ((if j ≤ 6 then j / 2 else (j - 2) / 2) + 1), ξ ^ k * axis l j k =
      ∑ j ∈ Finset.Ico (2 : ℕ) 7, exp (-ξ / 2) ^ j *
      ∑ k ∈ Finset.range (j / 2 + 1), ξ ^ k * axis l j k :=
    Finset.sum_congr rfl fun j hj => by
      rw [if_pos (by have := (Finset.mem_Ico.1 hj).2; omega)]
  rw [hS]
  simp only [axis_high l _ (show 6 < 7 by norm_num), axis_high l _ (show 6 < 8 by norm_num), mul_zero,
    Finset.sum_const_zero]
  ring

/-! ## The exterior stream at θ = π -/

lemma rot_phase_pi {j : ℕ} (hj2 : 2 ≤ j) (hj6 : j ≤ 6) :
    (Complex.exp (-Complex.I * (j : ℂ) * ((π : ℝ) : ℂ) / 2) * phase j).re = 0 := by
  have hr : Complex.exp (-Complex.I * (j : ℂ) * ((π : ℝ) : ℂ) / 2) = (-Complex.I) ^ j := by
    rw [show -Complex.I * (j : ℂ) * ((π : ℝ) : ℂ) / 2 = (j : ℂ) * (-(π : ℂ) / 2 * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_neg_pi_div_two_mul_I]
  rw [hr]
  interval_cases j <;> simp [phase, pow_succ]

lemma harmonic_at_pi (l ξ t : ℝ) : harmonic l ξ π t = 0 := by
  have hz : ((ξ : ℂ) + Complex.I * ((π - π : ℝ) : ℂ)) = ((ξ : ℝ) : ℂ) := by simp
  have hterm : ∀ j ∈ Finset.Ico (2 : ℕ) 7, ∀ m : ℕ,
      (Complex.exp (-Complex.I * (j : ℂ) * ((π : ℝ) : ℂ) / 2) * phase j * ((ξ : ℂ) + Complex.I * ((π - π : ℝ) : ℂ)) ^ m).re = 0 := by
    intro j hj m
    have hj' := Finset.mem_Ico.1 hj
    rw [hz, ← Complex.ofReal_pow, Complex.re_mul_ofReal, rot_phase_pi hj'.1 (by omega), zero_mul]
  simp only [harmonic_unfold']
  rw [Finset.sum_eq_zero fun j hj => by
    rw [Finset.sum_eq_zero fun m _ => by rw [hterm j hj m, mul_zero], mul_zero]]
  rw [div_self pi_ne_zero, Real.cos_pi_div_two]
  ring

lemma elementary_at_pi (l ξ t : ℝ) : elementary l ξ π t = 0 := by
  simp only [elementary]
  rw [rise_high (by linarith [pi_pos]) (by linarith [pi_pos]), sub_self, zero_mul]

open private b from Karman.BaseExterior in
lemma packet_at_pi (l : ℝ) {ξ : ℝ} (hξ : 1 ≤ ξ) : polynomialPacket l ξ π (exp (-ξ / 2)) = 0 := by
  have he : exp (-ξ / 2) ≤ 2 / 3 := by
    have h1 : 3 / 2 ≤ exp (ξ / 2) := by linarith [add_one_le_exp (ξ / 2)]
    have h2 : exp (-ξ / 2) * exp (ξ / 2) = 1 := by
      rw [← exp_add, show -ξ / 2 + ξ / 2 = 0 by ring, exp_zero]
    nlinarith [exp_pos (-ξ / 2)]
  have hv : 9 ≤ b * π / exp (-ξ / 2) := by
    rw [le_div_iff₀ (exp_pos _), show b = 12 / 5 from rfl]
    nlinarith [pi_gt_three]
  simp only [polynomialPacket]
  rw [rise_high (by linarith) hv, sub_self, zero_mul]

/-- **The exterior stream vanishes on the ray θ = π for ξ ≥ 1.** -/
lemma exterior_at_pi (l : ℝ) {ξ : ℝ} (hξ : 1 ≤ ξ) : exterior l ξ π = 0 := by
  simp only [exterior]
  rw [harmonic_at_pi, elementary_at_pi, packet_at_pi l hξ]
  ring

end Karman.MatchedAxisExt

/-! ## The matched stream -/

namespace Karman.Wake.Base
open Real


/-- **The matched polar stream vanishes on the ray θ = 0**, for every l and ξ, given the angular knot data. -/
theorem matched_axis_zero (hA : ∀ i, 2 ≤ i → i < 186 → AngularKnotsData i) (l ξ : ℝ) :
    matched l ξ 0 = 0 := by
  simp only [matched, interior]
  rw [Karman.MatchedAxisExt.exterior_at_zero, Real.sin_zero, Finset.sum_eq_zero fun i hi => by
    have hi' := Finset.mem_Ico.1 hi
    rw [Finset.sum_eq_zero fun j hj => by
      rw [angularBasis_at_zero (hA i hi'.1 hi'.2) (Finset.mem_range.1 hj), mul_zero], mul_zero]]
  ring

/-- **The matched polar stream vanishes on the ray θ = π**, for every l and ξ, given the angular knot data and
`AxisKnotData`. -/
theorem matched_axis_pi (hA : ∀ i, 2 ≤ i → i < 186 → AngularKnotsData i) (hX : AxisKnotData) (l ξ : ℝ) :
    matched l ξ π = 0 := by
  have hX' : 1 ≤ bx 167 := hX
  have hI : interior l ξ π = 0 := by
    simp only [interior]
    rw [Real.sin_pi, Finset.sum_eq_zero fun i hi => by
      have hi' := Finset.mem_Ico.1 hi
      rw [Finset.sum_eq_zero fun j hj => by
        rw [angularBasis_at_pi (hA i hi'.1 hi'.2) (Finset.mem_range.1 hj), mul_zero], mul_zero]]
    ring
  simp only [matched]
  rw [hI]
  by_cases hξ : ξ ≤ bx 167
  · rw [rise_low hξ]
    ring
  · rw [Karman.MatchedAxisExt.exterior_at_pi l (by linarith [not_le.1 hξ])]
    ring

end Karman.Wake.Base

#print axioms Karman.Wake.Base.basis_reflect
#print axioms Karman.Wake.Base.angularBasis_at_zero
#print axioms Karman.Wake.Base.angularBasis_at_pi
#print axioms Karman.MatchedAxisExt.exterior_at_zero
#print axioms Karman.MatchedAxisExt.exterior_at_pi
#print axioms Karman.Wake.Base.matched_axis_zero
#print axioms Karman.Wake.Base.matched_axis_pi
