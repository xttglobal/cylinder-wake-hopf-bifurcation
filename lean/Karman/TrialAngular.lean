import Karman.Hermite1D

/-! # Angular folding and tensor products: the generic layer of `Karman.TrialStream`

`notes/lean/trial-layer-spec.md`, Part B, item B2 and the analytic part of B4. No data.

* The triangle wave `rho θ = arccos (cos θ) ∈ [0, π]`: even, `2π`-periodic, `|θ|` on `[-π, π]`.
* B2 (`fold_hasDerivAt`, `fold_lip`, `fold_good1`): if `g` has one-sided derivatives `g'` on `[0, π]` (within
  `Icc 0 π`), `g' 0 = g' π = 0` and `g'` is `K`-Lipschitz on `[0, π]`, then `g ∘ rho` is differentiable on ℝ
  with derivative `foldD g'` (`= ± g' ∘ rho`, the sign of `sin θ`), which is `K`-Lipschitz; `g ∘ rho` and its
  derivative are bounded.
* `Good1 f`: `f : ℝ → ℝ` differentiable, bounded, with bounded `K`-Lipschitz derivative.
* `Reg2 u` (`u : ℂ → ℝ`) and `RegC Ψ` (`Ψ : ℂ → ℂ`): ℝ-differentiable with bounded Lipschitz derivative
  (`Reg2` also bounded values). `f ∘ re`, `f ∘ im` are `Reg2` for `Good1 f`; `Reg2` is closed under products;
  `L ∘ u` is `RegC` for `L : ℝ →L[ℝ] ℂ`; `RegC` is closed under finite sums.

Proof of B2 (one line): on each interval `[mπ, (m+1)π]` the wave is affine with slope `±1`, so `g ∘ rho` has
the one-sided derivatives of `g` there (chain rule within the interval); at the corners `mπ` both sides give
`± g' (0 or π) = 0`, and a Lipschitz bound across corners passes through a corner where the derivative is `0`.
-/

noncomputable section
namespace Karman.TrialAngular
open Set Filter Topology Real
open Karman.Hermite1D (LipOn)

/-! ## The triangle wave -/

/-- The triangle wave `ρ θ ∈ [0, π]`: even, `2π`-periodic, `ρ θ = |θ|` on `[-π, π]`. -/
def rho (θ : ℝ) : ℝ := arccos (cos θ)

theorem rho_mem (θ : ℝ) : rho θ ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩

theorem rho_neg (θ : ℝ) : rho (-θ) = rho θ := by simp only [rho, cos_neg]

theorem rho_add_two_pi (θ : ℝ) : rho (θ + 2 * π) = rho θ := by simp only [rho, cos_add_two_pi]

theorem rho_eq_abs {θ : ℝ} (h1 : -π ≤ θ) (h2 : θ ≤ π) : rho θ = |θ| := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h]; exact arccos_cos h h2
  · rw [abs_of_nonpos h, rho, ← cos_neg]; exact arccos_cos (by linarith) (by linarith)

theorem rho_up {k : ℤ} {s : ℝ} (h1 : (k : ℝ) * (2 * π) ≤ s) (h2 : s ≤ (k : ℝ) * (2 * π) + π) :
    rho s = s - k * (2 * π) := by
  rw [rho, ← cos_sub_int_mul_two_pi s k]; exact arccos_cos (by linarith) (by linarith)

theorem rho_down {k : ℤ} {s : ℝ} (h1 : (k : ℝ) * (2 * π) - π ≤ s) (h2 : s ≤ (k : ℝ) * (2 * π)) :
    rho s = k * (2 * π) - s := by
  rw [rho, ← cos_int_mul_two_pi_sub s k]; exact arccos_cos (by linarith) (by linarith)

theorem rho_of_sin_eq_zero {s : ℝ} (h : sin s = 0) : rho s = 0 ∨ rho s = π := by
  rcases sin_eq_zero_iff_cos_eq.1 h with h | h
  · left; rw [rho, h, arccos_one]
  · right; rw [rho, h, arccos_neg_one]

/-! ## B2: the folded function -/

/-- The derivative of `g ∘ rho`: `g' ∘ rho` with the sign of `sin θ` (the slope of the wave). -/
def foldD (g' : ℝ → ℝ) (θ : ℝ) : ℝ := if 0 ≤ sin θ then g' (rho θ) else -g' (rho θ)

section Fold
variable {g g' : ℝ → ℝ} {K : ℝ}

theorem foldD_of_sin_eq_zero (h0 : g' 0 = 0) (hπ : g' π = 0) {s : ℝ} (h : sin s = 0) :
    foldD g' s = 0 := by
  rcases rho_of_sin_eq_zero h with e | e <;> simp [foldD, e, h0, hπ]

theorem foldD_up {k : ℤ} {s : ℝ} (h1 : (k : ℝ) * (2 * π) ≤ s) (h2 : s ≤ (k : ℝ) * (2 * π) + π) :
    foldD g' s = g' (s - k * (2 * π)) := by
  have hs : 0 ≤ sin s := by
    rw [← sin_sub_int_mul_two_pi s k]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [foldD, if_pos hs, rho_up h1 h2]

theorem foldD_down (h0 : g' 0 = 0) (hπ : g' π = 0) {k : ℤ} {s : ℝ}
    (h1 : (k : ℝ) * (2 * π) - π ≤ s) (h2 : s ≤ (k : ℝ) * (2 * π)) :
    foldD g' s = -g' (k * (2 * π) - s) := by
  have hs : sin s ≤ 0 := by
    have := sin_nonneg_of_nonneg_of_le_pi (x := (k : ℝ) * (2 * π) - s) (by linarith) (by linarith)
    rw [sin_int_mul_two_pi_sub] at this
    linarith
  rcases hs.lt_or_eq with hs | hs
  · rw [foldD, if_neg (not_le.mpr hs), rho_down h1 h2]
  · rw [foldD_of_sin_eq_zero h0 hπ hs, ← rho_down h1 h2]
    rcases rho_of_sin_eq_zero hs with e | e <;> simp [e, h0, hπ]

variable (hd : ∀ y ∈ Icc 0 π, HasDerivWithinAt g (g' y) (Icc 0 π) y)
include hd

theorem fold_deriv_up (k : ℤ) {s : ℝ} (hs : s ∈ Icc ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π)) :
    HasDerivWithinAt (fun θ => g (rho θ)) (foldD g' s)
      (Icc ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π)) s := by
  set c : ℝ := (k : ℝ) * (2 * π)
  have h1 : HasDerivWithinAt (fun θ : ℝ => θ - c) 1 (Icc c (c + π)) s :=
    ((hasDerivAt_id' s).sub_const c).hasDerivWithinAt
  have h2 := (hd (s - c) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp s h1
    (fun y hy => show y - c ∈ Icc 0 π from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [mul_one] at h2
  rw [foldD_up hs.1 hs.2]
  exact h2.congr (fun y hy => by simp only [Function.comp, rho_up hy.1 hy.2]; rfl)
    (by simp only [Function.comp, rho_up hs.1 hs.2]; rfl)

theorem fold_deriv_down (h0 : g' 0 = 0) (hπ : g' π = 0) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) * (2 * π) - π) ((k : ℝ) * (2 * π))) :
    HasDerivWithinAt (fun θ => g (rho θ)) (foldD g' s)
      (Icc ((k : ℝ) * (2 * π) - π) ((k : ℝ) * (2 * π))) s := by
  set c : ℝ := (k : ℝ) * (2 * π)
  have h1 : HasDerivWithinAt (fun θ : ℝ => c - θ) (-1) (Icc (c - π) c) s :=
    ((hasDerivAt_id' s).const_sub c).hasDerivWithinAt
  have h2 := (hd (c - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s h1
    (fun y hy => show c - y ∈ Icc 0 π from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  rw [mul_neg_one] at h2
  rw [foldD_down h0 hπ hs.1 hs.2]
  exact h2.congr (fun y hy => by simp only [Function.comp, rho_down hy.1 hy.2]; rfl)
    (by simp only [Function.comp, rho_down hs.1 hs.2]; rfl)

omit hd in
theorem lip_up (hL : LipOn K g' (Icc 0 π)) (k : ℤ) :
    LipOn K (foldD g') (Icc ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π)) := by
  set c : ℝ := (k : ℝ) * (2 * π)
  have L : LipOn K (fun s => g' (s - c)) (Icc c (c + π)) := fun x hx y hy => by
    have := hL (x - c) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (y - c)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rwa [show x - c - (y - c) = x - y by ring] at this
  exact L.congr fun x hx => foldD_up hx.1 hx.2

omit hd in
theorem lip_down (h0 : g' 0 = 0) (hπ : g' π = 0) (hL : LipOn K g' (Icc 0 π)) (k : ℤ) :
    LipOn K (foldD g') (Icc ((k : ℝ) * (2 * π) - π) ((k : ℝ) * (2 * π))) := by
  set c : ℝ := (k : ℝ) * (2 * π)
  have L : LipOn K (fun s => -g' (c - s)) (Icc (c - π) c) := fun x hx y hy => by
    have := hL (c - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (c - y)
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [show c - x - (c - y) = -(x - y) by ring, abs_neg] at this
    rw [show -g' (c - x) - -g' (c - y) = -(g' (c - x) - g' (c - y)) by ring, abs_neg]
    exact this
  exact L.congr fun x hx => foldD_down h0 hπ hx.1 hx.2

/-- The interval `[mπ, (m+1)π]`, on which the wave is affine. -/
abbrev J (m : ℤ) : Set ℝ := Icc ((m : ℝ) * π) (((m : ℝ) + 1) * π)

theorem fold_piece (h0 : g' 0 = 0) (hπ : g' π = 0) (hL : LipOn K g' (Icc 0 π)) (m : ℤ) :
    (∀ s ∈ J m, HasDerivWithinAt (fun θ => g (rho θ)) (foldD g' s) (J m) s) ∧
      LipOn K (foldD g') (J m) := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · have e : J m = Icc ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π) := by
      rw [J, hk]; push_cast; congr 1 <;> ring
    rw [e]
    exact ⟨fun s hs => fold_deriv_up hd k hs, lip_up hL k⟩
  · have e : J m = Icc (((k + 1 : ℤ) : ℝ) * (2 * π) - π) (((k + 1 : ℤ) : ℝ) * (2 * π)) := by
      rw [J, hk]; push_cast; congr 1 <;> ring
    rw [e]
    exact ⟨fun s hs => fold_deriv_down hd h0 hπ (k + 1) hs, lip_down h0 hπ hL (k + 1)⟩

omit hd in
theorem floor_bounds (θ : ℝ) : ((⌊θ / π⌋ : ℤ) : ℝ) * π ≤ θ ∧ θ < (((⌊θ / π⌋ : ℤ) : ℝ) + 1) * π :=
  ⟨(le_div_iff₀ pi_pos).1 (Int.floor_le _), (div_lt_iff₀ pi_pos).1 (Int.lt_floor_add_one _)⟩

omit hd in
theorem hasDerivAt_of_sides {f : ℝ → ℝ} {d a b θ : ℝ} (ha : a < θ) (hb : θ < b)
    (hl : HasDerivWithinAt f d (Icc a θ) θ) (hr : HasDerivWithinAt f d (Icc θ b) θ) :
    HasDerivAt f d θ := by
  have h1 := hl.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ha)
  have h2 := hr.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hb)
  have h3 := h1.union h2
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at h3
  exact h3

/-- B2, differentiability: `g ∘ rho` is differentiable on ℝ with derivative `foldD g'`. -/
theorem fold_hasDerivAt (h0 : g' 0 = 0) (hπ : g' π = 0) (hL : LipOn K g' (Icc 0 π)) (θ : ℝ) :
    HasDerivAt (fun θ => g (rho θ)) (foldD g' θ) θ := by
  obtain ⟨hm1, hm2⟩ := floor_bounds θ
  generalize ⌊θ / π⌋ = m at hm1 hm2
  have P := fold_piece hd h0 hπ hL
  have hθ : θ ∈ J m := ⟨hm1, hm2.le⟩
  have hr : HasDerivWithinAt (fun θ => g (rho θ)) (foldD g' θ) (Icc θ (((m : ℝ) + 1) * π)) θ :=
    ((P m).1 θ hθ).mono fun y hy => ⟨hm1.trans hy.1, hy.2⟩
  rcases hm1.lt_or_eq with hlt | heq
  · refine hasDerivAt_of_sides hlt hm2 ?_ hr
    exact ((P m).1 θ hθ).mono fun y hy => ⟨hy.1, hy.2.trans hm2.le⟩
  · have hθ' : θ ∈ J (m - 1) := ⟨by push_cast; linarith [pi_pos], by push_cast; linarith⟩
    refine hasDerivAt_of_sides (a := ((m : ℝ) - 1) * π) (by linarith [pi_pos]) hm2 ?_ hr
    exact ((P (m - 1)).1 θ hθ').mono fun y hy => ⟨by push_cast; linarith [hy.1], by
      push_cast; linarith [hy.2]⟩

omit hd in
/-- A function that is `K`-Lipschitz on every `[mp, (m+1)p]` and vanishes at every `mp` is `K`-Lipschitz. -/
theorem lip_of_pieces {F : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    (hpc : ∀ m : ℤ, LipOn K F (Icc ((m : ℝ) * p) (((m : ℝ) + 1) * p)))
    (hz : ∀ m : ℤ, F ((m : ℝ) * p) = 0) (x y : ℝ) : |F x - F y| ≤ K * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (not_le.mp hxy).le
  have hx1 : ((⌊x / p⌋ : ℤ) : ℝ) * p ≤ x := (le_div_iff₀ hp).1 (Int.floor_le _)
  have hx2 : x < (((⌊x / p⌋ : ℤ) : ℝ) + 1) * p := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one _)
  have hy1 : ((⌊y / p⌋ : ℤ) : ℝ) * p ≤ y := (le_div_iff₀ hp).1 (Int.floor_le _)
  have hy2 : y < (((⌊y / p⌋ : ℤ) : ℝ) + 1) * p := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one _)
  have hab : ⌊x / p⌋ ≤ ⌊y / p⌋ := Int.floor_mono (div_le_div_of_nonneg_right hxy hp.le)
  generalize ⌊x / p⌋ = a at hx1 hx2 hab
  generalize ⌊y / p⌋ = b at hy1 hy2 hab
  rcases hab.lt_or_eq with hab | hab
  · have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hz1 : F (((a : ℝ) + 1) * p) = 0 := by have := hz (a + 1); push_cast at this; exact this
    have h1 := hpc a x ⟨hx1, hx2.le⟩ (((a : ℝ) + 1) * p) ⟨by nlinarith, le_rfl⟩
    have h2 := hpc b ((b : ℝ) * p) ⟨le_rfl, by nlinarith⟩ y ⟨hy1, hy2.le⟩
    rw [hz1, sub_zero, abs_of_nonpos (by linarith : x - ((a : ℝ) + 1) * p ≤ 0)] at h1
    rw [hz b, zero_sub, abs_neg, abs_of_nonpos (by linarith : (b : ℝ) * p - y ≤ 0)] at h2
    have hpab : ((a : ℝ) + 1) * p ≤ (b : ℝ) * p := mul_le_mul_of_nonneg_right hab' hp.le
    calc |F x - F y| ≤ |F x| + |F y| := by simpa using abs_sub_le (F x) 0 (F y)
      _ ≤ K * (-(x - ((a : ℝ) + 1) * p)) + K * (-((b : ℝ) * p - y)) := add_le_add h1 h2
      _ = K * ((y - x) - ((b : ℝ) * p - ((a : ℝ) + 1) * p)) := by ring
      _ ≤ K * (y - x) := mul_le_mul_of_nonneg_left (by linarith) hK
      _ = K * |x - y| := by rw [abs_of_nonpos (by linarith), neg_sub]
  · exact hpc a x ⟨hx1, hx2.le⟩ y ⟨by rw [hab]; exact hy1, by rw [hab]; exact hy2.le⟩

omit hd in
/-- B2, Lipschitz derivative: `foldD g'` is `K`-Lipschitz on ℝ. -/
theorem fold_lip (h0 : g' 0 = 0) (hπ : g' π = 0) (hK : 0 ≤ K) (hL : LipOn K g' (Icc 0 π))
    (x y : ℝ) : |foldD g' x - foldD g' y| ≤ K * |x - y| := by
  refine lip_of_pieces pi_pos hK (fun m => ?_) (fun m => foldD_of_sin_eq_zero h0 hπ (sin_int_mul_pi m)) x y
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · have e : Icc ((m : ℝ) * π) (((m : ℝ) + 1) * π) = Icc ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π) := by
      rw [hk]; push_cast; congr 1 <;> ring
    rw [e]; exact lip_up hL k
  · have e : Icc ((m : ℝ) * π) (((m : ℝ) + 1) * π) =
        Icc (((k + 1 : ℤ) : ℝ) * (2 * π) - π) (((k + 1 : ℤ) : ℝ) * (2 * π)) := by
      rw [hk]; push_cast; congr 1 <;> ring
    rw [e]; exact lip_down h0 hπ hL (k + 1)

end Fold

/-! ## One-dimensional regularity class -/

/-- `f` is differentiable on ℝ, bounded, with bounded and `K`-Lipschitz derivative (`K ≥ 0`). -/
def Good1 (f : ℝ → ℝ) : Prop :=
  ∃ f' : ℝ → ℝ, ∃ M0 M1 K : ℝ, 0 ≤ K ∧ (∀ x, HasDerivAt f (f' x) x) ∧ (∀ x, |f x| ≤ M0) ∧
    (∀ x, |f' x| ≤ M1) ∧ ∀ x y, |f' x - f' y| ≤ K * |x - y|

theorem good1_const (c : ℝ) : Good1 (fun _ => c) :=
  ⟨fun _ => 0, |c|, 0, 0, le_rfl, fun x => hasDerivAt_const x c, fun _ => le_rfl, fun _ => by simp,
    fun _ _ => by simp⟩

/-- A continuous function vanishing off `[A, B]` is bounded. -/
theorem bdd_of_zero_outside {f : ℝ → ℝ} (hc : Continuous f) (A B : ℝ)
    (h : ∀ x, x < A ∨ B < x → f x = 0) : ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc A B
  · exact (by simpa [Real.norm_eq_abs] using hC x hx : |f x| ≤ C).trans (le_max_left _ _)
  · rw [h x (by simp only [mem_Icc, not_and_or, not_le] at hx; exact hx), abs_zero]
    exact le_max_right _ _

/-- A function with derivative `f'` everywhere, `f'` `K`-Lipschitz, both vanishing off `[A, B]`, is `Good1`. -/
theorem good1_of_support {f f' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hl : ∀ x y, |f' x - f' y| ≤ K * |x - y|) (A B : ℝ) (h0 : ∀ x, x < A ∨ B < x → f x = 0)
    (h1 : ∀ x, x < A ∨ B < x → f' x = 0) : Good1 f := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have cf' : Continuous f' :=
    (Karman.Hermite1D.LipOn.lipschitzWith (K := K) fun x _ y _ => hl x y).continuous
  obtain ⟨M0, hM0⟩ := bdd_of_zero_outside cf A B h0
  obtain ⟨M1, hM1⟩ := bdd_of_zero_outside cf' A B h1
  exact ⟨f', M0, M1, K, hK, hd, hM0, hM1, hl⟩

/-- B2, assembled: the fold of `g` is `Good1`. -/
theorem fold_good1 {g g' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ y ∈ Icc 0 π, HasDerivWithinAt g (g' y) (Icc 0 π) y) (h0 : g' 0 = 0) (hπ : g' π = 0)
    (hL : LipOn K g' (Icc 0 π)) : Good1 (fun θ => g (rho θ)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := π)).exists_bound_of_continuousOn
    (f := g) fun y hy => (hd y hy).continuousWithinAt
  refine ⟨foldD g', C, K * π, K, hK, fold_hasDerivAt hd h0 hπ hL, fun θ => ?_, fun θ => ?_,
    fold_lip h0 hπ hK hL⟩
  · simpa [Real.norm_eq_abs] using hC _ (rho_mem θ)
  · have hb : |g' (rho θ)| ≤ K * π := by
      have := hL (rho θ) (rho_mem θ) 0 ⟨le_rfl, pi_pos.le⟩
      rw [h0, sub_zero, sub_zero, abs_of_nonneg (rho_mem θ).1] at this
      exact this.trans (mul_le_mul_of_nonneg_left (rho_mem θ).2 hK)
    unfold foldD
    split_ifs
    · exact hb
    · rwa [abs_neg]

/-- The fold is even and `2π`-periodic. -/
theorem fold_even_periodic (g : ℝ → ℝ) (θ : ℝ) :
    g (rho (-θ)) = g (rho θ) ∧ g (rho (θ + 2 * π)) = g (rho θ) := by
  rw [rho_neg, rho_add_two_pi]; exact ⟨rfl, rfl⟩

/-! ## Two variables -/

/-- `u : ℂ → ℝ` is ℝ-differentiable, bounded, with bounded Lipschitz derivative. -/
def Reg2 (u : ℂ → ℝ) : Prop :=
  Differentiable ℝ u ∧ (∃ M, ∀ w, |u w| ≤ M) ∧ (∃ M, ∀ w, ‖fderiv ℝ u w‖ ≤ M) ∧
    ∃ K, ∀ w z, ‖fderiv ℝ u w - fderiv ℝ u z‖ ≤ K * ‖w - z‖

/-- `Ψ : ℂ → ℂ` is ℝ-differentiable with bounded Lipschitz derivative. -/
def RegC (Ψ : ℂ → ℂ) : Prop :=
  Differentiable ℝ Ψ ∧ (∃ M, ∀ w, ‖fderiv ℝ Ψ w‖ ≤ M) ∧
    ∃ K, ∀ w z, ‖fderiv ℝ Ψ w - fderiv ℝ Ψ z‖ ≤ K * ‖w - z‖

theorem reg2_comp_clm {f : ℝ → ℝ} (hf : Good1 f) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    Reg2 (fun w => f (L w)) := by
  obtain ⟨f', M0, M1, K, hK, hd, h0, h1, hl⟩ := hf
  have hD : ∀ w, HasFDerivAt (fun w => f (L w)) (f' (L w) • L) w := fun w =>
    (hd (L w)).comp_hasFDerivAt w L.hasFDerivAt
  have hfd : ∀ w, fderiv ℝ (fun w => f (L w)) w = f' (L w) • L := fun w => (hD w).fderiv
  refine ⟨fun w => (hD w).differentiableAt, ⟨M0, fun w => h0 _⟩, ⟨M1, fun w => ?_⟩, ⟨K, fun w z => ?_⟩⟩
  · rw [hfd, norm_smul, Real.norm_eq_abs]
    calc |f' (L w)| * ‖L‖ ≤ M1 * 1 := mul_le_mul (h1 _) hL (norm_nonneg _) ((abs_nonneg (f' (L w))).trans (h1 (L w)))
      _ = M1 := mul_one _
  · rw [hfd, hfd, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hLw : |L w - L z| ≤ ‖w - z‖ := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (w - z)))
    calc |f' (L w) - f' (L z)| * ‖L‖ ≤ (K * ‖w - z‖) * 1 :=
          mul_le_mul ((hl _ _).trans (mul_le_mul_of_nonneg_left hLw hK)) hL (norm_nonneg _)
            (mul_nonneg hK (norm_nonneg _))
      _ = K * ‖w - z‖ := mul_one _

theorem reg2_re {f : ℝ → ℝ} (hf : Good1 f) : Reg2 (fun w => f w.re) := by
  have := reg2_comp_clm hf Complex.reCLM (le_of_eq Complex.reCLM_norm)
  simpa only [Complex.reCLM_apply] using this

theorem reg2_im {f : ℝ → ℝ} (hf : Good1 f) : Reg2 (fun w => f w.im) := by
  have := reg2_comp_clm hf Complex.imCLM (le_of_eq Complex.imCLM_norm)
  simpa only [Complex.imCLM_apply] using this

theorem norm_smul_sub_smul_le {a b : ℝ} {A B : ℂ →L[ℝ] ℝ} :
    ‖a • A - b • B‖ ≤ |a - b| * ‖A‖ + |b| * ‖A - B‖ := by
  calc ‖a • A - b • B‖ = ‖(a - b) • A + b • (A - B)‖ := by
        congr 1; ext v
        simp only [sub_apply, add_apply,
          smul_apply, smul_eq_mul]
        ring
    _ ≤ ‖(a - b) • A‖ + ‖b • (A - B)‖ := norm_add_le _ _
    _ = |a - b| * ‖A‖ + |b| * ‖A - B‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem reg2_mul {u v : ℂ → ℝ} (hu : Reg2 u) (hv : Reg2 v) : Reg2 (fun w => u w * v w) := by
  obtain ⟨du, ⟨A0, hA0⟩, ⟨A1, hA1⟩, ⟨KA, hKA⟩⟩ := hu
  obtain ⟨dv, ⟨B0, hB0⟩, ⟨B1, hB1⟩, ⟨KB, hKB⟩⟩ := hv
  have hD : ∀ w, HasFDerivAt (fun w => u w * v w) (u w • fderiv ℝ v w + v w • fderiv ℝ u w) w :=
    fun w => (du w).hasFDerivAt.mul (dv w).hasFDerivAt
  have hfd : ∀ w, fderiv ℝ (fun w => u w * v w) w = u w • fderiv ℝ v w + v w • fderiv ℝ u w :=
    fun w => (hD w).fderiv
  have mv : ∀ {f : ℂ → ℝ} {C : ℝ}, Differentiable ℝ f → (∀ w, ‖fderiv ℝ f w‖ ≤ C) →
      ∀ w z, |f w - f z| ≤ C * ‖w - z‖ := fun {f C} df hC w z => by
    have := (convex_univ : Convex ℝ (univ : Set ℂ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => df x) (fun x _ => hC x) (mem_univ z) (mem_univ w)
    simpa [Real.norm_eq_abs] using this
  have nA0 : 0 ≤ A0 := (abs_nonneg _).trans (hA0 0)
  have nB0 : 0 ≤ B0 := (abs_nonneg _).trans (hB0 0)
  have nA1 : 0 ≤ A1 := (norm_nonneg _).trans (hA1 0)
  have nB1 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  refine ⟨fun w => (hD w).differentiableAt, ⟨A0 * B0, fun w => ?_⟩, ⟨A0 * B1 + B0 * A1, fun w => ?_⟩,
    ⟨A1 * B1 + A0 * KB + B1 * A1 + B0 * KA, fun w z => ?_⟩⟩
  · rw [abs_mul]; exact mul_le_mul (hA0 w) (hB0 w) (abs_nonneg _) nA0
  · rw [hfd]
    calc ‖u w • fderiv ℝ v w + v w • fderiv ℝ u w‖
        ≤ ‖u w • fderiv ℝ v w‖ + ‖v w • fderiv ℝ u w‖ := norm_add_le _ _
      _ = |u w| * ‖fderiv ℝ v w‖ + |v w| * ‖fderiv ℝ u w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ A0 * B1 + B0 * A1 :=
          add_le_add (mul_le_mul (hA0 w) (hB1 w) (norm_nonneg _) nA0)
            (mul_le_mul (hB0 w) (hA1 w) (norm_nonneg _) nB0)
  · rw [hfd, hfd]
    have e : u w • fderiv ℝ v w + v w • fderiv ℝ u w - (u z • fderiv ℝ v z + v z • fderiv ℝ u z) =
        (u w • fderiv ℝ v w - u z • fderiv ℝ v z) + (v w • fderiv ℝ u w - v z • fderiv ℝ u z) := by abel
    rw [e]
    have t1 := (norm_smul_sub_smul_le (a := u w) (b := u z) (A := fderiv ℝ v w) (B := fderiv ℝ v z))
    have t2 := (norm_smul_sub_smul_le (a := v w) (b := v z) (A := fderiv ℝ u w) (B := fderiv ℝ u z))
    have s1 : |u w - u z| * ‖fderiv ℝ v w‖ ≤ (A1 * ‖w - z‖) * B1 :=
      mul_le_mul (mv du hA1 w z) (hB1 w) (norm_nonneg _) (mul_nonneg nA1 (norm_nonneg _))
    have s2 : |u z| * ‖fderiv ℝ v w - fderiv ℝ v z‖ ≤ A0 * (KB * ‖w - z‖) :=
      mul_le_mul (hA0 z) (hKB w z) (norm_nonneg _) nA0
    have s3 : |v w - v z| * ‖fderiv ℝ u w‖ ≤ (B1 * ‖w - z‖) * A1 :=
      mul_le_mul (mv dv hB1 w z) (hA1 w) (norm_nonneg _) (mul_nonneg nB1 (norm_nonneg _))
    have s4 : |v z| * ‖fderiv ℝ u w - fderiv ℝ u z‖ ≤ B0 * (KA * ‖w - z‖) :=
      mul_le_mul (hB0 z) (hKA w z) (norm_nonneg _) nB0
    calc ‖(u w • fderiv ℝ v w - u z • fderiv ℝ v z) + (v w • fderiv ℝ u w - v z • fderiv ℝ u z)‖
        ≤ ‖u w • fderiv ℝ v w - u z • fderiv ℝ v z‖ + ‖v w • fderiv ℝ u w - v z • fderiv ℝ u z‖ :=
          norm_add_le _ _
      _ ≤ (A1 * ‖w - z‖) * B1 + A0 * (KB * ‖w - z‖) + ((B1 * ‖w - z‖) * A1 + B0 * (KA * ‖w - z‖)) :=
          add_le_add (t1.trans (add_le_add s1 s2)) (t2.trans (add_le_add s3 s4))
      _ = (A1 * B1 + A0 * KB + B1 * A1 + B0 * KA) * ‖w - z‖ := by ring

theorem regC_clm_comp {u : ℂ → ℝ} (hu : Reg2 u) (L : ℝ →L[ℝ] ℂ) : RegC (fun w => L (u w)) := by
  obtain ⟨du, -, ⟨A1, hA1⟩, ⟨KA, hKA⟩⟩ := hu
  have hD : ∀ w, HasFDerivAt (fun w => L (u w)) (L.comp (fderiv ℝ u w)) w := fun w =>
    L.hasFDerivAt.comp w (du w).hasFDerivAt
  have hfd : ∀ w, fderiv ℝ (fun w => L (u w)) w = L.comp (fderiv ℝ u w) := fun w => (hD w).fderiv
  refine ⟨fun w => (hD w).differentiableAt, ⟨‖L‖ * A1, fun w => ?_⟩, ⟨‖L‖ * KA, fun w z => ?_⟩⟩
  · rw [hfd]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hA1 w) (norm_nonneg _))
  · rw [hfd, hfd, ← ContinuousLinearMap.comp_sub, mul_assoc]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hKA w z) (norm_nonneg _))

theorem regC_const (c : ℂ) : RegC (fun _ => c) := by
  refine ⟨fun _ => differentiableAt_const c, ⟨0, fun w => by simp⟩, ⟨0, fun w z => by simp⟩⟩

theorem regC_add {Φ Ψ : ℂ → ℂ} (hΦ : RegC Φ) (hΨ : RegC Ψ) : RegC (fun w => Φ w + Ψ w) := by
  obtain ⟨d1, ⟨M1, hM1⟩, ⟨K1, hK1⟩⟩ := hΦ
  obtain ⟨d2, ⟨M2, hM2⟩, ⟨K2, hK2⟩⟩ := hΨ
  have hfd : ∀ w, fderiv ℝ (fun w => Φ w + Ψ w) w = fderiv ℝ Φ w + fderiv ℝ Ψ w := fun w =>
    fderiv_add (d1 w) (d2 w)
  refine ⟨fun w => (d1 w).add (d2 w), ⟨M1 + M2, fun w => ?_⟩, ⟨K1 + K2, fun w z => ?_⟩⟩
  · rw [hfd]; exact (norm_add_le _ _).trans (add_le_add (hM1 w) (hM2 w))
  · rw [hfd, hfd, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hK1 w z) (hK2 w z))

theorem regC_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i ∈ s, RegC (F i)) :
    RegC (fun w => ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regC_const 0
  | insert a s ha ih =>
    have e : (fun w => ∑ i ∈ insert a s, F i w) = fun w => F a w + ∑ i ∈ s, F i w := by
      funext w; rw [Finset.sum_insert ha]
    rw [e]
    exact regC_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `L (c f(Re w) g(Im w))`-type terms: the product of two `Good1` functions of `Re w` and `Im w`, mapped
by `r ↦ r • c`, is `RegC`. -/
theorem regC_tensor {f g : ℝ → ℝ} (hf : Good1 f) (hg : Good1 g) (c : ℂ) :
    RegC (fun w => c * ((f w.re * g w.im : ℝ) : ℂ)) := by
  have h := regC_clm_comp (reg2_mul (reg2_re hf) (reg2_im hg))
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c)
  have e : (fun w : ℂ => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) (f w.re * g w.im)) =
      fun w => c * ((f w.re * g w.im : ℝ) : ℂ) := by
    funext w
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Complex.real_smul]
    exact mul_comm _ _
  rw [← e]; exact h

/-- What `StreamHyp` asks of the derivative, from `RegC`. -/
theorem RegC.lipschitz {Ψ : ℂ → ℂ} (h : RegC Ψ) : ∃ K : NNReal, LipschitzWith K (fderiv ℝ Ψ) := by
  obtain ⟨-, -, ⟨K, hK⟩⟩ := h
  exact ⟨Real.toNNReal K, LipschitzWith.of_dist_le' fun w z => by simpa [dist_eq_norm] using hK w z⟩

end Karman.TrialAngular

#print axioms Karman.TrialAngular.fold_hasDerivAt
#print axioms Karman.TrialAngular.fold_lip
#print axioms Karman.TrialAngular.fold_good1
#print axioms Karman.TrialAngular.regC_tensor
#print axioms Karman.TrialAngular.regC_sum
