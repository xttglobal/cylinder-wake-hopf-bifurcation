import Karman.SepStress
import Karman.TrialStream

/-! # The separation streams and the odd stream feature (factorisation, stream part, Module B)

`notes/lean/factorisation/stream-briefs.md`, Module B; shapes and boundary conditions
`notes/lean/factorisation/channels.md` §2 (read from `../karman` at 26d4411, element.cpp, fem.py, separation.py).

* §1 The odd fold `oddFold g θ = sgn(sin θ) · g (ρ θ)` (`ρ` the triangle wave of `TrialAngular`): for `g` with
  one-sided derivative `g'` on `[0, π]`, `g'` Lipschitz there and `g 0 = g π = 0`, the odd fold is `Good1` with
  derivative `g' ∘ ρ` (`oddFold_good1`). No condition on `g'` at the ends (the even fold needs `g' 0 = g' π = 0`).
* §2 Every degree-7 Hermite basis function (`Hermite1D.basisFn`, all `6n + 2` dofs, end knots included) has a
  one-sided derivative on `[t 0, t n]` that is Lipschitz there (`basis_deriv_input`).
* §3 On a separation mesh `M : SepStress.Mesh` and coefficients `cs : ℕ → ℕ → ℂ` (radial dof `a < 6n₁ + 2`, angular
  dof `b < 6n₂ + 2`, Hermite1D numbering `6q` value, `6q+1` slope, `6q+2+m` bubble `m`), the program's stream
  `sepPsi M par c₀ cs (ξ + iθ)`: `c₀` for `ξ ≤ 0`, `0` for `ξ ≥ t₁ n₁`, and in between
  `s(θ) · Σ_{a,b} cs a b A_a(ξ) B_b(ρ θ)` with `s = 1` (parity 'e', `par = true`) or `s = sgn(sin θ)` ('o').
  The program's boundary conditions on the dofs: `WallBC`, `AxisBC`, `OuterBC` (`SepBC` = all three).
  Proved: `sepPsi_streamHyp` (`StreamHyp (sepPsi M par c₀ cs) c₀ (t₁ n₁)` under `SepBC`), `sepPsi_even`
  (parity 'e', no hypothesis), `sepPsi_odd` (parity 'o', under `SepBC`).
* §4 `em_streamField_odd`: for an odd `StreamHyp` stream, `em (streamField Ψ) = flatFeatureO (streamFlat κ Ψ)`.

The degree-5 records (p = 5) are the subspace `P5 cs` (bubbles `m ≥ 2` zero); the program's p = 5 dof `4q + r`
is the dof `6q + r` here.

Control: `controls/SepStreamFail.lean`.
-/

noncomputable section
namespace Karman.Wake
namespace SepStream
open Set Real
open Karman.Hermite1D Karman.TrialAngular Karman.Wake.TrialStream
open scoped ComplexConjugate

/-! ## 1. The odd fold -/

/-- `1` where `sin θ ≥ 0`, `−1` otherwise: the slope of the triangle wave `ρ`. -/
def sgnSin (θ : ℝ) : ℝ := if 0 ≤ sin θ then 1 else -1

/-- Odd `2π`-periodic extension of `g` on `[0, π]`: `sgn(sin θ) · g (ρ θ)`. -/
def oddFold (g : ℝ → ℝ) (θ : ℝ) : ℝ := sgnSin θ * g (rho θ)

lemma oddFold_eq_foldD (g : ℝ → ℝ) : oddFold g = foldD g := by
  funext θ; unfold oddFold sgnSin foldD; split_ifs <;> ring

lemma oddFold_periodic (g : ℝ → ℝ) (θ : ℝ) : oddFold g (θ + 2 * π) = oddFold g θ := by
  simp only [oddFold, sgnSin, rho_add_two_pi, sin_add_two_pi]

lemma oddFold_neg {g : ℝ → ℝ} (h0 : g 0 = 0) (hπ : g π = 0) (θ : ℝ) :
    oddFold g (-θ) = -oddFold g θ := by
  rcases lt_trichotomy (sin θ) 0 with h | h | h
  · simp only [oddFold, sgnSin, rho_neg, sin_neg, if_pos (by linarith : (0 : ℝ) ≤ -sin θ),
      if_neg (not_le.mpr h)]
    ring
  · rcases rho_of_sin_eq_zero h with e | e <;> simp [oddFold, e, rho_neg, h0, hπ]
  · simp only [oddFold, sgnSin, rho_neg, sin_neg, if_neg (not_le.mpr (by linarith : -sin θ < 0)),
      if_pos h.le]
    ring

/-- A function `K`-Lipschitz on every `[m p, (m+1) p]` is `K`-Lipschitz on ℝ. -/
theorem lip_glue {F : ℝ → ℝ} {p K : ℝ} (hp : 0 < p)
    (hpc : ∀ m : ℤ, LipOn K F (Icc ((m : ℝ) * p) (((m : ℝ) + 1) * p))) (x y : ℝ) :
    |F x - F y| ≤ K * |x - y| := by
  have key : ∀ d : ℕ, ∀ a : ℤ, ∀ x y : ℝ, x ∈ Icc ((a : ℝ) * p) (((a : ℝ) + 1) * p) →
      y ∈ Icc (((a + d : ℤ) : ℝ) * p) ((((a + d : ℤ) : ℝ) + 1) * p) → x ≤ y →
      |F x - F y| ≤ K * (y - x) := by
    intro d
    induction d with
    | zero =>
      intro a x y hx hy hxy
      have := hpc a x hx y (by simpa using hy)
      rwa [abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub] at this
    | succ d ih =>
      intro a x y hx hy hxy
      have hc1 : ((a : ℝ) + 1) * p ∈ Icc ((a : ℝ) * p) (((a : ℝ) + 1) * p) := ⟨by nlinarith, le_rfl⟩
      have hc2 : ((a : ℝ) + 1) * p ∈ Icc (((a + 1 : ℤ) : ℝ) * p) ((((a + 1 : ℤ) : ℝ) + 1) * p) := by
        push_cast; exact ⟨le_rfl, by nlinarith⟩
      have e : ((a + 1) + (d : ℤ) : ℤ) = a + ((d + 1 : ℕ) : ℤ) := by push_cast; ring
      have hy' : y ∈ Icc ((((a + 1) + (d : ℤ) : ℤ) : ℝ) * p) (((((a + 1) + (d : ℤ) : ℤ) : ℝ) + 1) * p) := by
        rw [e]; exact hy
      have hcy : ((a : ℝ) + 1) * p ≤ y := by
        have h1 := hy'.1
        push_cast at h1
        nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hp.le]
      have h1 := hpc a x hx _ hc1
      rw [abs_of_nonpos (by linarith [hx.2] : x - ((a : ℝ) + 1) * p ≤ 0), neg_sub] at h1
      have h2 := ih (a + 1) _ y hc2 hy' hcy
      calc |F x - F y| ≤ |F x - F (((a : ℝ) + 1) * p)| + |F (((a : ℝ) + 1) * p) - F y| :=
            abs_sub_le _ _ _
        _ ≤ K * (((a : ℝ) + 1) * p - x) + K * (y - ((a : ℝ) + 1) * p) := add_le_add h1 h2
        _ = K * (y - x) := by ring
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (not_le.mp hxy).le
  have hx1 : ((⌊x / p⌋ : ℤ) : ℝ) * p ≤ x := (le_div_iff₀ hp).1 (Int.floor_le _)
  have hx2 : x < (((⌊x / p⌋ : ℤ) : ℝ) + 1) * p := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one _)
  have hy1 : ((⌊y / p⌋ : ℤ) : ℝ) * p ≤ y := (le_div_iff₀ hp).1 (Int.floor_le _)
  have hy2 : y < (((⌊y / p⌋ : ℤ) : ℝ) + 1) * p := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one _)
  have hab : ⌊x / p⌋ ≤ ⌊y / p⌋ := Int.floor_mono (div_le_div_of_nonneg_right hxy hp.le)
  generalize ⌊x / p⌋ = a at hx1 hx2 hab
  generalize ⌊y / p⌋ = b at hy1 hy2 hab
  have eb : a + (((b - a).toNat : ℕ) : ℤ) = b := by omega
  have := key (b - a).toNat a x y ⟨hx1, hx2.le⟩ (by rw [eb]; exact ⟨hy1, hy2.le⟩) hxy
  rwa [abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub]

section OddFold
variable {g g' : ℝ → ℝ} {K : ℝ}

/-- On every `[m π, (m+1) π]`, `g' ∘ ρ` is `K`-Lipschitz. -/
theorem rhoLip_piece (hL : LipOn K g' (Icc 0 π)) (m : ℤ) : LipOn K (fun s => g' (rho s)) (TrialAngular.J m) := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · have e : TrialAngular.J m = Icc ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π) := by
      rw [TrialAngular.J, hk]; push_cast; congr 1 <;> ring
    rw [e]
    set c : ℝ := (k : ℝ) * (2 * π)
    have L : LipOn K (fun s => g' (s - c)) (Icc c (c + π)) := fun x hx y hy => by
      have := hL (x - c) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (y - c)
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rwa [show x - c - (y - c) = x - y by ring] at this
    exact L.congr fun x hx => by simp only [rho_up hx.1 hx.2]; rfl
  · have e : TrialAngular.J m = Icc (((k + 1 : ℤ) : ℝ) * (2 * π) - π) (((k + 1 : ℤ) : ℝ) * (2 * π)) := by
      rw [TrialAngular.J, hk]; push_cast; congr 1 <;> ring
    rw [e]
    set c : ℝ := ((k + 1 : ℤ) : ℝ) * (2 * π)
    have L : LipOn K (fun s => g' (c - s)) (Icc (c - π) c) := fun x hx y hy => by
      have := hL (c - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (c - y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rwa [show c - x - (c - y) = -(x - y) by ring, abs_neg] at this
    exact L.congr fun x hx => by simp only [rho_down hx.1 hx.2]; rfl

/-- `g' ∘ ρ` is `K`-Lipschitz on ℝ. -/
theorem rhoLip (hL : LipOn K g' (Icc 0 π)) (x y : ℝ) :
    |g' (rho x) - g' (rho y)| ≤ K * |x - y| :=
  lip_glue (F := fun s => g' (rho s)) pi_pos (fun m => rhoLip_piece hL m) x y

variable (hd : ∀ y ∈ Icc 0 π, HasDerivWithinAt g (g' y) (Icc 0 π) y) (h0 : g 0 = 0) (hπ : g π = 0)
include hd

theorem odd_deriv_up (k : ℤ) {s : ℝ} (hs : s ∈ Icc ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π)) :
    HasDerivWithinAt (foldD g) (g' (rho s)) (Icc ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π)) s := by
  set c : ℝ := (k : ℝ) * (2 * π)
  have h1 : HasDerivWithinAt (fun θ : ℝ => θ - c) 1 (Icc c (c + π)) s :=
    ((hasDerivAt_id' s).sub_const c).hasDerivWithinAt
  have h2 := (hd (s - c) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp s h1
    (fun y hy => show y - c ∈ Icc 0 π from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [mul_one] at h2
  rw [rho_up hs.1 hs.2]
  exact h2.congr (fun y hy => by rw [foldD_up hy.1 hy.2]; rfl) (by rw [foldD_up hs.1 hs.2]; rfl)

include h0 hπ in
theorem odd_deriv_down (k : ℤ) {s : ℝ} (hs : s ∈ Icc ((k : ℝ) * (2 * π) - π) ((k : ℝ) * (2 * π))) :
    HasDerivWithinAt (foldD g) (g' (rho s)) (Icc ((k : ℝ) * (2 * π) - π) ((k : ℝ) * (2 * π))) s := by
  set c : ℝ := (k : ℝ) * (2 * π)
  have h1 : HasDerivWithinAt (fun θ : ℝ => c - θ) (-1) (Icc (c - π) c) s :=
    ((hasDerivAt_id' s).const_sub c).hasDerivWithinAt
  have h2 := ((hd (c - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s h1
    (fun y hy => show c - y ∈ Icc 0 π from ⟨by linarith [hy.2], by linarith [hy.1]⟩)).neg
  rw [mul_neg_one, neg_neg] at h2
  rw [rho_down hs.1 hs.2]
  exact h2.congr (fun y hy => by rw [foldD_down h0 hπ hy.1 hy.2]; rfl)
    (by rw [foldD_down h0 hπ hs.1 hs.2]; rfl)

include h0 hπ in
theorem odd_piece (m : ℤ) : ∀ s ∈ TrialAngular.J m, HasDerivWithinAt (foldD g) (g' (rho s)) (TrialAngular.J m) s := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · have e : TrialAngular.J m = Icc ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π) := by
      rw [TrialAngular.J, hk]; push_cast; congr 1 <;> ring
    rw [e]
    exact fun s hs => odd_deriv_up hd k hs
  · have e : TrialAngular.J m = Icc (((k + 1 : ℤ) : ℝ) * (2 * π) - π) (((k + 1 : ℤ) : ℝ) * (2 * π)) := by
      rw [TrialAngular.J, hk]; push_cast; congr 1 <;> ring
    rw [e]
    exact fun s hs => odd_deriv_down hd h0 hπ (k + 1) hs

include h0 hπ in
/-- The odd fold is differentiable on ℝ with derivative `g' ∘ ρ`. -/
theorem oddFold_hasDerivAt (θ : ℝ) : HasDerivAt (oddFold g) (g' (rho θ)) θ := by
  rw [oddFold_eq_foldD]
  obtain ⟨hm1, hm2⟩ := floor_bounds θ
  generalize ⌊θ / π⌋ = m at hm1 hm2
  have P := odd_piece hd h0 hπ
  have hθ : θ ∈ TrialAngular.J m := ⟨hm1, hm2.le⟩
  have hr : HasDerivWithinAt (foldD g) (g' (rho θ)) (Icc θ (((m : ℝ) + 1) * π)) θ :=
    ((P m) θ hθ).mono fun y hy => ⟨hm1.trans hy.1, hy.2⟩
  rcases hm1.lt_or_eq with hlt | heq
  · refine hasDerivAt_of_sides hlt hm2 ?_ hr
    exact ((P m) θ hθ).mono fun y hy => ⟨hy.1, hy.2.trans hm2.le⟩
  · have hθ' : θ ∈ TrialAngular.J (m - 1) := ⟨by push_cast; linarith [pi_pos], by push_cast; linarith⟩
    refine hasDerivAt_of_sides (a := ((m : ℝ) - 1) * π) (by linarith [pi_pos]) hm2 ?_ hr
    exact ((P (m - 1)) θ hθ').mono fun y hy => ⟨by push_cast; linarith [hy.1], by
      push_cast; linarith [hy.2]⟩

include h0 hπ in
/-- **The odd fold is `Good1`** (`g` zero at `0` and `π`, no condition on `g'` at the ends). -/
theorem oddFold_good1 (hK : 0 ≤ K) (hL : LipOn K g' (Icc 0 π)) : Good1 (oddFold g) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := π)).exists_bound_of_continuousOn
    (f := g) fun y hy => (hd y hy).continuousWithinAt
  refine ⟨fun θ => g' (rho θ), C, |g' 0| + K * π, K, hK, oddFold_hasDerivAt hd h0 hπ,
    fun θ => ?_, fun θ => ?_, rhoLip hL⟩
  · have hg : |g (rho θ)| ≤ C := by simpa [Real.norm_eq_abs] using hC _ (rho_mem θ)
    unfold oddFold sgnSin
    split_ifs
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  · have := hL (rho θ) (rho_mem θ) 0 ⟨le_rfl, pi_pos.le⟩
    rw [sub_zero, abs_of_nonneg (rho_mem θ).1] at this
    have h2 : K * rho θ ≤ K * π := mul_le_mul_of_nonneg_left (rho_mem θ).2 hK
    calc |g' (rho θ)| = |(g' (rho θ) - g' 0) + g' 0| := by ring_nf
      _ ≤ |g' (rho θ) - g' 0| + |g' 0| := abs_add_le _ _
      _ ≤ |g' 0| + K * π := by linarith

end OddFold

/-! ## 2. One-sided derivatives of every Hermite basis function on `[t 0, t n]` -/

section Basis
variable {t : ℕ → ℝ} {n : ℕ} (ht : ∀ j < n, t j < t (j + 1)) (hn : 0 < n)
include ht hn

theorem knot_deriv_input {l r q : ℕ} (hp : Pair l r) (hq : q ≤ n) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ y ∈ Icc (t 0) (t n), HasDerivWithinAt (knotGen t (cellFn t) n q l r)
        (knotGen t (cellFnD t) n q l r y) (Icc (t 0) (t n)) y) ∧
      LipOn K (knotGen t (cellFnD t) n q l r) (Icc (t 0) (t n)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · exact ⟨_, cellLip_nonneg t 0 r,
      fun y hy => (knot_zero_hasDerivWithinAt hp ht hn hy.1).mono Icc_subset_Ici_self,
      (knot_zero_lip hp ht hn).mono_set Icc_subset_Ici_self⟩
  rcases (show q = n ∨ q < n by omega) with rfl | hqn
  · exact ⟨_, cellLip_nonneg t _ l,
      fun y hy => (knot_last_hasDerivWithinAt hp ht hn hy.2).mono Icc_subset_Iic_self,
      (knot_last_lip hp ht hn).mono_set Icc_subset_Iic_self⟩
  · exact ⟨_, (cellLip_nonneg t _ _).trans (le_max_left _ _),
      fun y _ => (knot_mid_hasDerivAt hp ht hq0 hqn y).hasDerivWithinAt,
      fun x _ y _ => knot_mid_lip hp ht hq0 hqn x y⟩

/-- Every basis function (end-knot dofs included) has a one-sided derivative on `[t 0, t n]`,
Lipschitz there. -/
theorem basis_deriv_input {b : ℕ} (hb : b < 6 * n + 2) :
    ∃ g' : ℝ → ℝ, ∃ K : ℝ, 0 ≤ K ∧
      (∀ y ∈ Icc (t 0) (t n), HasDerivWithinAt (basisFn t n b) (g' y) (Icc (t 0) (t n)) y) ∧
      LipOn K g' (Icc (t 0) (t n)) := by
  rcases basis_cases n b with ⟨q, rfl, e⟩ | ⟨q, rfl, e⟩ | ⟨q, m, hm, rfl, e⟩ <;> rw [e]
  · obtain ⟨K, hK, hd, hL⟩ := knot_deriv_input ht hn pair_val (q := q) (by omega)
    exact ⟨_, K, hK, hd, hL⟩
  · obtain ⟨K, hK, hd, hL⟩ := knot_deriv_input ht hn pair_slope (q := q) (by omega)
    exact ⟨_, K, hK, hd, hL⟩
  · have hqn : q < n := by omega
    exact ⟨bubFnD t q m, _, cellLip_nonneg t q (m + 4),
      fun y _ => (bub_hasDerivAt hm ht hqn y).hasDerivWithinAt, fun x _ y _ => bub_lip hm ht hqn x y⟩

end Basis

/-! ## 3. The separation streams -/

section Stream
variable (M : SepStress.Mesh)

/-- Radial shape `A_a = basisFn t₁ n₁ a` (the slope shapes carry the ξ-derivative, as the program's `tabs`). -/
def radA (a : ℕ) : ℝ → ℝ := basisFn M.t₁ M.n₁ a

/-- Angular shape `B_b = basisFn t₂ n₂ b` on `[0, π]` (true angle). -/
def angB (b : ℕ) : ℝ → ℝ := basisFn M.t₂ M.n₂ b

/-- The tensor sum `Σ_{a < 6n₁+2, b < 6n₂+2} cs a b A_a(ξ) B_b(φ)` on the half strip. -/
def tensorSum (cs : ℕ → ℕ → ℂ) (ξ φ : ℝ) : ℂ :=
  ∑ a ∈ Finset.range (6 * M.n₁ + 2), ∑ b ∈ Finset.range (6 * M.n₂ + 2),
    cs a b * ((radA M a ξ * angB M b φ : ℝ) : ℂ)

/-- The parity factor: `1` for parity 'e' (`par = true`), `sgn(sin θ)` for 'o' (`par = false`). -/
def parSign (par : Bool) (θ : ℝ) : ℝ := if par then 1 else sgnSin θ

/-- **The separation program's stream** `Ψ(ξ + iθ)`: `c₀` on the wall side `ξ ≤ 0`, `0` beyond the outer knot
`ξ ≥ t₁ n₁`, and in between the tensor sum at the folded angle `ρ θ`, times `sgn(sin θ)` for parity 'o'. -/
def sepPsi (par : Bool) (c₀ : ℂ) (cs : ℕ → ℕ → ℂ) (w : ℂ) : ℂ :=
  if w.re ≤ 0 then c₀
  else if M.t₁ M.n₁ ≤ w.re then 0
  else ((parSign par w.im : ℝ) : ℂ) * tensorSum M cs w.re (rho w.im)

/-- Wall conditions on the dofs of radial row `0` (value) and `1` (ξ-slope) (fem.py:33,35): row `1` is zero; row `0`
is `c₀` at the angular node values (`b ≡ 0 mod 6`) and zero elsewhere for 'e' (Ψ = c₀, Ψ_ξ = 0), zero for 'o'
with `c₀ = 0` (Ψ = Ψ_ξ = 0). -/
def WallBC (par : Bool) (c₀ : ℂ) (cs : ℕ → ℕ → ℂ) : Prop :=
  (∀ b < 6 * M.n₂ + 2, cs 0 b = if par = true ∧ b % 6 = 0 then c₀ else 0) ∧
    (∀ b < 6 * M.n₂ + 2, cs 1 b = 0) ∧ (par = false → c₀ = 0)

/-- Axis conditions (fem.py:33): 'e': the angular slope dofs at `θ = 0, π` are zero (Ψ_θ = 0); 'o': the angular
value dofs at `θ = 0, π` are zero (Ψ = 0). -/
def AxisBC (par : Bool) (cs : ℕ → ℕ → ℂ) : Prop :=
  ∀ a < 6 * M.n₁ + 2,
    cond par (cs a 1 = 0 ∧ cs a (6 * M.n₂ + 1) = 0) (cs a 0 = 0 ∧ cs a (6 * M.n₂) = 0)

/-- Outer conditions (fem.py:34): value and ξ-slope dofs at the outer knot are zero (Ψ = Ψ_ξ = 0). -/
def OuterBC (cs : ℕ → ℕ → ℂ) : Prop :=
  ∀ b < 6 * M.n₂ + 2, cs (6 * M.n₁) b = 0 ∧ cs (6 * M.n₁ + 1) b = 0

/-- The program's boundary conditions. -/
structure SepBC (par : Bool) (c₀ : ℂ) (cs : ℕ → ℕ → ℂ) : Prop where
  wall : WallBC M par c₀ cs
  axis : AxisBC M par cs
  outer : OuterBC M cs

/-- The degree-5 subspace (records with p = 5): bubbles `m ≥ 2` (dofs `6q+4`, `6q+5`) zero in both directions. -/
def P5 (cs : ℕ → ℕ → ℂ) : Prop :=
  ∀ a b, (a % 6 = 4 ∨ a % 6 = 5 ∨ b % 6 = 4 ∨ b % 6 = 5) → cs a b = 0

/-- The angular factor of a term: `B_b ∘ ρ` ('e') or the odd fold of `B_b` ('o'). -/
def angG (par : Bool) (b : ℕ) (θ : ℝ) : ℝ := parSign par θ * angB M b (rho θ)

/-- The stream written through globally regular pieces: the wall function of knot `0` (extended by `1`)
and the inner radial rows `2 ≤ a < 6n₁`. -/
def regForm (par : Bool) (c₀ : ℂ) (cs : ℕ → ℕ → ℂ) (w : ℂ) : ℂ :=
  c₀ * ((wallFn M.t₁ w.re : ℝ) : ℂ) +
    ∑ a ∈ Finset.Ico 2 (6 * M.n₁), ∑ b ∈ Finset.range (6 * M.n₂ + 2),
      cs a b * ((radA M a w.re * angG M par b w.im : ℝ) : ℂ)

lemma h01 : M.t₁ 0 < M.t₁ (0 + 1) := M.mono₁ 0 M.pos₁

lemma t1_le_last : M.t₁ (0 + 1) ≤ M.t₁ M.n₁ :=
  t_mono M.mono₁ (by have := M.pos₁; omega) le_rfl

lemma xmax_pos : 0 < M.t₁ M.n₁ := by
  have := h01 M
  rw [M.zero₁] at this
  exact this.trans_le (t1_le_last M)

lemma angPU (θ : ℝ) : ∑ j ∈ Finset.range (M.n₂ + 1), angB M (6 * j) (rho θ) = 1 := by
  have := sum_val_eq_one M.mono₂ M.pos₂ (y := rho θ) (by rw [M.zero₂, M.last₂]; exact rho_mem θ)
  simpa [angB] using this

lemma angB_zero0 {b : ℕ} (hb : b < 6 * M.n₂ + 2) (h0 : b ≠ 0) : angB M b 0 = 0 := by
  have := basis_at_knot M.mono₂ M.pos₂ hb (Nat.zero_le _) (show b ≠ 6 * 0 by omega)
  rwa [M.zero₂] at this

lemma angB_zeroπ {b : ℕ} (hb : b < 6 * M.n₂ + 2) (hπ : b ≠ 6 * M.n₂) : angB M b π = 0 := by
  have := basis_at_knot M.mono₂ M.pos₂ hb le_rfl hπ
  rwa [M.last₂] at this

lemma angG_even (b : ℕ) : angG M true b = fun θ => angB M b (rho θ) := by
  funext θ; simp [angG, parSign]

lemma angG_odd (b : ℕ) : angG M false b = oddFold (angB M b) := by
  funext θ; simp [angG, parSign, oddFold]

lemma angG_good1_even {b : ℕ} (hb : b < 6 * M.n₂ + 2) (h1 : b ≠ 1) (h2 : b ≠ 6 * M.n₂ + 1) :
    Good1 (angG M true b) := by
  rw [angG_even]
  obtain ⟨g', K, hK, hd, h0, hπ, hL⟩ := basis_fold_input M.mono₂ M.pos₂ hb h1 h2
  rw [M.zero₂, M.last₂] at hd hL
  rw [M.zero₂] at h0
  rw [M.last₂] at hπ
  exact fold_good1 hK hd h0 hπ hL

lemma angG_good1_odd {b : ℕ} (hb : b < 6 * M.n₂ + 2) (h0 : b ≠ 0) (hπ : b ≠ 6 * M.n₂) :
    Good1 (angG M false b) := by
  rw [angG_odd]
  obtain ⟨g', K, hK, hd, hL⟩ := basis_deriv_input M.mono₂ M.pos₂ hb
  rw [M.zero₂, M.last₂] at hd hL
  exact oddFold_good1 hd (angB_zero0 M hb h0) (angB_zeroπ M hb hπ) hK hL

/-- Splitting off radial rows `0`, `1`, `N`, `N + 1`. -/
lemma sum_split (f : ℕ → ℂ) {N : ℕ} (hN : 2 ≤ N) (h1 : f 1 = 0) (hN0 : f N = 0) (hN1 : f (N + 1) = 0) :
    ∑ a ∈ Finset.range (N + 2), f a = f 0 + ∑ a ∈ Finset.Ico 2 N, f a := by
  rw [show N + 2 = N + 1 + 1 from rfl, Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ N,
    ← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_succ _ 1, Finset.sum_range_one, h1, hN0, hN1]
  simp only [add_zero]

lemma row0_even {c₀ : ℂ} {cs : ℕ → ℕ → ℂ} (hw : WallBC M true c₀ cs) {ξ : ℝ} (hξ : 0 ≤ ξ) (θ : ℝ) :
    ∑ b ∈ Finset.range (6 * M.n₂ + 2), cs 0 b * ((radA M 0 ξ * angB M b (rho θ) : ℝ) : ℂ) =
      c₀ * ((wallFn M.t₁ ξ : ℝ) : ℂ) := by
  have e1 : ∀ b ∈ Finset.range (6 * M.n₂ + 2), cs 0 b * ((radA M 0 ξ * angB M b (rho θ) : ℝ) : ℂ) =
      if b % 6 = 0 then c₀ * ((radA M 0 ξ * angB M b (rho θ) : ℝ) : ℂ) else 0 := fun b hb => by
    rw [hw.1 b (Finset.mem_range.1 hb)]
    by_cases h : b % 6 = 0 <;> simp [h]
  rw [Finset.sum_congr rfl e1,
    sum_mod6 (fun b => c₀ * ((radA M 0 ξ * angB M b (rho θ) : ℝ) : ℂ)) M.n₂, ← Finset.mul_sum]
  congr 1
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, angPU M θ, mul_one, radA,
    ← wall_eq_basis (h01 M) M.n₁ (by rw [M.zero₁]; exact hξ)]

lemma row_zero {cs : ℕ → ℕ → ℂ} {a : ℕ} (hz : ∀ b < 6 * M.n₂ + 2, cs a b = 0) (ξ φ : ℝ) :
    ∑ b ∈ Finset.range (6 * M.n₂ + 2), cs a b * ((radA M a ξ * angB M b φ : ℝ) : ℂ) = 0 :=
  Finset.sum_eq_zero fun b hb => by rw [hz b (Finset.mem_range.1 hb), zero_mul]

/-- Between the wall and the outer knot, `sepPsi` is `regForm` (all boundary conditions used). -/
theorem tensor_mid {par : Bool} {c₀ : ℂ} {cs : ℕ → ℕ → ℂ} (h : SepBC M par c₀ cs) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (θ : ℝ) : ((parSign par θ : ℝ) : ℂ) * tensorSum M cs ξ (rho θ) =
      c₀ * ((wallFn M.t₁ ξ : ℝ) : ℂ) + ∑ a ∈ Finset.Ico 2 (6 * M.n₁),
        ∑ b ∈ Finset.range (6 * M.n₂ + 2), cs a b * ((radA M a ξ * angG M par b θ : ℝ) : ℂ) := by
  have hN : 2 ≤ 6 * M.n₁ := by have := M.pos₁; omega
  rw [tensorSum, sum_split _ hN (row_zero M (fun b hb => h.wall.2.1 b hb) ξ _)
    (row_zero M (fun b hb => (h.outer b hb).1) ξ _) (row_zero M (fun b hb => (h.outer b hb).2) ξ _)]
  cases par
  · have hc : c₀ = 0 := h.wall.2.2 rfl
    have r0 : ∑ b ∈ Finset.range (6 * M.n₂ + 2), cs 0 b * ((radA M 0 ξ * angB M b (rho θ) : ℝ) : ℂ) = 0 :=
      row_zero M (fun b hb => by rw [h.wall.1 b hb]; simp) ξ _
    rw [r0, hc, zero_add, zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [angG]
    push_cast
    ring
  · rw [row0_even M h.wall hξ θ]
    simp only [parSign, if_true, Complex.ofReal_one, one_mul, angG]

/-- **Under the boundary conditions `sepPsi` is the regular form** (on all of ℂ). -/
theorem sepPsi_eq_regForm {par : Bool} {c₀ : ℂ} {cs : ℕ → ℕ → ℂ} (h : SepBC M par c₀ cs) :
    sepPsi M par c₀ cs = regForm M par c₀ cs := by
  funext w
  by_cases h0 : w.re ≤ 0
  · have hS : ∑ a ∈ Finset.Ico 2 (6 * M.n₁), ∑ b ∈ Finset.range (6 * M.n₂ + 2),
        cs a b * ((radA M a w.re * angG M par b w.im : ℝ) : ℂ) = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by
        obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 ha
        rw [radA, basis_zero_left M.mono₁ M.pos₁ (by omega) (Nat.zero_le _) (by omega)
          (by rw [M.zero₁]; exact h0)]
        simp
    rw [sepPsi, if_pos h0, regForm, wall_of_le (by rw [M.zero₁]; exact h0), hS]
    simp
  by_cases h1 : M.t₁ M.n₁ ≤ w.re
  · have hS : ∑ a ∈ Finset.Ico 2 (6 * M.n₁), ∑ b ∈ Finset.range (6 * M.n₂ + 2),
        cs a b * ((radA M a w.re * angG M par b w.im : ℝ) : ℂ) = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by
        obtain ⟨-, h3⟩ := Finset.mem_Ico.1 ha
        rw [radA, basis_zero_right M.mono₁ M.pos₁ le_rfl h3 h1]
        simp
    rw [sepPsi, if_neg h0, if_pos h1, regForm, wall_of_ge (h01 M) ((t1_le_last M).trans h1), hS]
    simp
  · rw [sepPsi, if_neg h0, if_neg h1, regForm]
    exact tensor_mid M h (not_le.mp h0).le w.im

theorem regForm_regC {par : Bool} {c₀ : ℂ} {cs : ℕ → ℕ → ℂ} (h : SepBC M par c₀ cs) :
    RegC (regForm M par c₀ cs) := by
  have hW : RegC (fun w : ℂ => c₀ * ((wallFn M.t₁ w.re : ℝ) : ℂ)) := by
    have := regC_tensor (f := wallFn M.t₁) (g := fun _ => 1) (wall_good1 (h01 M)) (good1_const 1) c₀
    simpa using this
  have hS : RegC (fun w : ℂ => ∑ a ∈ Finset.Ico 2 (6 * M.n₁), ∑ b ∈ Finset.range (6 * M.n₂ + 2),
      cs a b * ((radA M a w.re * angG M par b w.im : ℝ) : ℂ)) := by
    refine regC_sum _ _ fun a ha => regC_sum _ _ fun b hb => ?_
    obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 ha
    have hb' := Finset.mem_range.1 hb
    have hA : Good1 (radA M a) := basis_good1 M.mono₁ M.pos₁ h2 h3
    have hz : cs a b = 0 →
        RegC (fun w : ℂ => cs a b * ((radA M a w.re * angG M par b w.im : ℝ) : ℂ)) := fun hc => by
      have e : (fun w : ℂ => cs a b * ((radA M a w.re * angG M par b w.im : ℝ) : ℂ)) = fun _ => 0 := by
        funext w; simp [hc]
      rw [e]; exact regC_const 0
    have hax := h.axis a (by omega)
    cases par
    · simp only [cond] at hax
      by_cases e0 : b = 0
      · subst e0; exact hz hax.1
      by_cases eπ : b = 6 * M.n₂
      · subst eπ; exact hz hax.2
      exact regC_tensor hA (angG_good1_odd M hb' e0 eπ) _
    · simp only [cond] at hax
      by_cases e1 : b = 1
      · subst e1; exact hz hax.1
      by_cases e2 : b = 6 * M.n₂ + 1
      · subst e2; exact hz hax.2
      exact regC_tensor hA (angG_good1_even M hb' e1 e2) _
  exact regC_add hW hS

/-- **The separation stream satisfies `StreamHyp`** with wall value `c₀` and outer radius `t₁ n₁`. -/
theorem sepPsi_streamHyp {par : Bool} {c₀ : ℂ} {cs : ℕ → ℕ → ℂ} (h : SepBC M par c₀ cs) :
    StreamHyp (sepPsi M par c₀ cs) c₀ (M.t₁ M.n₁) where
  diff := by rw [sepPsi_eq_regForm M h]; exact (regForm_regC M h).1
  lip := by rw [sepPsi_eq_regForm M h]; exact (regForm_regC M h).lipschitz
  bound := by rw [sepPsi_eq_regForm M h]; exact (regForm_regC M h).2.1
  periodic := fun w => by
    have hre : (w + 2 * (π : ℂ) * Complex.I).re = w.re := by simp
    have him : (w + 2 * (π : ℂ) * Complex.I).im = w.im + 2 * π := by simp
    simp only [sepPsi, hre, him, rho_add_two_pi, parSign, sgnSin, sin_add_two_pi]
  wall := fun w hw => by rw [sepPsi, if_pos hw]
  far := fun w hw => by rw [sepPsi, if_neg (not_le.mpr ((xmax_pos M).trans_le hw)), if_pos hw]

/-- **Parity 'e'**: `Ψ(w̄) = Ψ(w)` (no hypothesis). -/
theorem sepPsi_even (c₀ : ℂ) (cs : ℕ → ℕ → ℂ) (w : ℂ) :
    sepPsi M true c₀ cs (conj w) = sepPsi M true c₀ cs w := by
  simp [sepPsi, parSign, rho_neg]

/-- **Parity 'o'**: `Ψ(w̄) = −Ψ(w)` (boundary conditions: `c₀ = 0`, `Ψ = 0` on the axis). -/
theorem sepPsi_odd {c₀ : ℂ} {cs : ℕ → ℕ → ℂ} (h : SepBC M false c₀ cs) (w : ℂ) :
    sepPsi M false c₀ cs (conj w) = -sepPsi M false c₀ cs w := by
  have hc : c₀ = 0 := h.wall.2.2 rfl
  rw [sepPsi_eq_regForm M h, regForm, regForm, Complex.conj_re, Complex.conj_im, hc]
  simp only [zero_mul, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hax := h.axis a (by have := Finset.mem_Ico.1 ha; omega)
  simp only [cond] at hax
  have hb' := Finset.mem_range.1 hb
  by_cases e0 : b = 0
  · subst e0; rw [hax.1]; simp
  by_cases eπ : b = 6 * M.n₂
  · rw [eπ, hax.2]; simp
  rw [angG_odd, oddFold_neg (angB_zero0 M hb' e0) (angB_zeroπ M hb' eπ)]
  push_cast
  ring

end Stream

/-! ## 4. The odd stream feature -/

section OddFeature
open Stress MeasureTheory

variable {Ψ : ℂ → ℂ}

lemma fderiv_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) (w : ℂ) :
    fderiv ℝ Ψ w = -((fderiv ℝ Ψ (conj w)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
  have e : Ψ = -(Ψ ∘ Complex.conjCLE) := funext fun v => by simp [ho]
  conv_lhs => rw [e]
  rw [fderiv_neg, Complex.conjCLE.comp_right_fderiv, Complex.conjCLE_apply]

lemma fderiv2_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) (w a u : ℂ) :
    fderiv ℝ (fderiv ℝ Ψ) w a u = -fderiv ℝ (fderiv ℝ Ψ) (conj w) (conj a) (conj u) := by
  let Φ : (ℂ →L[ℝ] ℂ) ≃L[ℝ] (ℂ →L[ℝ] ℂ) :=
    ContinuousLinearEquiv.arrowCongr Complex.conjCLE.symm (ContinuousLinearEquiv.refl ℝ ℂ)
  have hΦ : ∀ L : ℂ →L[ℝ] ℂ, Φ L = L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := fun L =>
    ContinuousLinearMap.ext fun v => by simp [Φ]
  have e : fderiv ℝ Ψ = -(Φ ∘ (fderiv ℝ Ψ ∘ Complex.conjCLE)) := funext fun v => by
    simp only [Pi.neg_apply, Function.comp_apply, hΦ, Complex.conjCLE_apply]
    exact fderiv_odd ho v
  rw [show fderiv ℝ (fderiv ℝ Ψ) w = fderiv ℝ (-(Φ ∘ (fderiv ℝ Ψ ∘ Complex.conjCLE))) w from
    congrArg (fun f => fderiv ℝ f w) e, fderiv_neg, Φ.comp_fderiv, Complex.conjCLE.comp_right_fderiv]
  simp [hΦ]

lemma lapLP_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) (w : ℂ) : lapLP Ψ (conj w) = -lapLP Ψ w := by
  simp only [lapLP]
  rw [fderiv2_odd ho w 1 1, fderiv2_odd ho w Complex.I Complex.I]
  simp
  ring

lemma dξ_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) (w : ℂ) : dξ Ψ (conj w) = -dξ Ψ w := by
  simp only [dξ]
  rw [fderiv_odd ho w]
  simp

lemma dθ_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) (w : ℂ) : dθ Ψ (conj w) = dθ Ψ w := by
  simp only [dθ]
  rw [fderiv_odd ho w]
  simp

lemma conj_pt {θ : ℝ} (ξ : ℝ) (h : θ < 0) :
    (ξ : ℂ) + ((|θ| : ℝ) : ℂ) * Complex.I = conj ((ξ : ℂ) + (θ : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [abs_of_neg h]

/-- For an odd stream, the odd extension of its half-strip features is the full-strip triple itself. -/
theorem flatOddExt_streamFlat (ho : ∀ w, Ψ (conj w) = -Ψ w) (κ : ℝ) :
    flatOddExt (streamFlat κ Ψ) = streamFlat κ Ψ := by
  funext i ξ θ
  fin_cases i
  · show sgnR θ * (((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ ((ξ : ℂ) + ((|θ| : ℝ) : ℂ) * Complex.I)) =
      ((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ ((ξ : ℂ) + (θ : ℂ) * Complex.I)
    unfold sgnR
    split_ifs with h
    · rw [conj_pt ξ h, lapLP_odd ho]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  · show sgnR θ * (((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ ((ξ : ℂ) + ((|θ| : ℝ) : ℂ) * Complex.I)) =
      ((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ ((ξ : ℂ) + (θ : ℂ) * Complex.I)
    unfold sgnR
    split_ifs with h
    · rw [conj_pt ξ h, dξ_odd ho]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  · show ((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ ((ξ : ℂ) + ((|θ| : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ ((ξ : ℂ) + (θ : ℂ) * Complex.I)
    by_cases h : θ < 0
    · rw [conj_pt ξ h, dθ_odd ho]
    · rw [abs_of_nonneg (not_lt.1 h)]

lemma curl_pt_full (κ : ℝ) {x : Point} (hx : x ∈ Ω) :
    -c2 * ((Complex.normSq (toC x) : ℂ)⁻¹ * lapLP Ψ (lp x)) = curlFnFull (streamFlat κ Ψ) x := by
  have h1 := norm_inv_exp_re hx
  have h2 : ((‖toC x‖⁻¹ : ℝ) : ℂ) * ((Real.exp (-(lp x).re) : ℝ) : ℂ) =
      (Complex.normSq (toC x) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, h1, Complex.ofReal_inv]
  simp only [curlFnFull, streamFlat, Matrix.cons_val_zero]
  rw [Complex.re_add_im, ← h2]
  ring

lemma vel_pt_full {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) (κ : ℝ) {x : Point} (hx : x ∈ Ω) :
    ((Real.sqrt κ : ℝ) : ℂ) • VK.vec (curlOf c2 (liftStream Ψ c₀)) x = velFnFull (streamFlat κ Ψ) x := by
  have hz := StreamHyp.toC_ne_zero_of_mem hx
  obtain ⟨e0, e1⟩ := h.curlOf_liftStream_apply c2 hz (Complex.exp_log hz)
  have hp : ((lp x).re : ℂ) + ((lp x).im : ℂ) * Complex.I = lp x := Complex.re_add_im _
  ext k
  fin_cases k
  · simp only [velFnFull, streamFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, VK.vec_apply,
      PiLp.toLp_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
    rw [hp, e0, ← Stress.lp]
    ring
  · simp only [velFnFull, streamFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, VK.vec_apply,
      PiLp.toLp_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
    rw [hp, e1, ← Stress.lp]
    ring

/-- **`em` of a stream field is the full-strip feature of its flat triple** (no parity hypothesis). -/
theorem em_streamField_full {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) (κ : ℝ) [Fact (0 < κ)] :
    VK.em κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ)) = flatFeatureFull (streamFlat κ Ψ) := by
  set v := streamField Ψ c₀ ξL h κ
  have hc : VK.curlMap κ (VK.toVκ κ v) = VK.curlL.compLpL 2 dx (VK.γ₀ₗ κ v) := by
    simp only [VK.curlMap, ContinuousLinearMap.comp_apply, VK.γ_toVκ, VK.γ₀_apply]
  have h1 : (VK.curlMap κ (VK.toVκ κ v) : Point → ℂ) =ᵐ[dx] curlFnFull (streamFlat κ Ψ) := by
    rw [hc]
    filter_upwards [VK.curlL.coeFn_compLpL (VK.γ₀ₗ κ v), VK.coeFn_γ₀ₗ κ v,
      StreamHyp.ae_curlAt_liftStream h c2, ae_restrict_mem VK.isOpen_Ω.measurableSet]
      with x hx1 hx2 hx3 hx
    rw [hx1, hx2, VK.curlL_gvec, streamField_val]
    rw [show ((Real.sqrt 2 : ℂ))⁻¹ = c2 from rfl, hx3]
    exact curl_pt_full κ hx
  have h2 : ((((Real.sqrt κ : ℝ) : ℂ) • VK.ι κ (VK.toVκ κ v) : VK.Mass) :
      Point → EuclideanSpace ℂ Idx) =ᵐ[dx] velFnFull (streamFlat κ Ψ) := by
    rw [VK.ι_toVκ, VK.ι₀_apply]
    filter_upwards [Lp.coeFn_smul (((Real.sqrt κ : ℝ) : ℂ)) (VK.ι₀ₗ κ v), VK.coeFn_ι₀ₗ κ v,
      ae_restrict_mem VK.isOpen_Ω.measurableSet] with x hx1 hx2 hx
    rw [hx1, Pi.smul_apply, hx2, streamField_val]
    exact vel_pt_full h κ hx
  have m1 : MemLp (curlFnFull (streamFlat κ Ψ)) 2 dx := (Lp.memLp _).ae_eq h1
  have m2 : MemLp (velFnFull (streamFlat κ Ψ)) 2 dx := (Lp.memLp _).ae_eq h2
  rw [flatFeatureFull, dif_pos ⟨m1, m2⟩, VK.em_apply]
  congr 1
  exact Prod.ext (Lp.ext (h1.trans (MemLp.coeFn_toLp m1).symm))
    (Lp.ext (h2.trans (MemLp.coeFn_toLp m2).symm))

/-- **The odd version of `em_streamField`**: for `Ψ` odd under `w ↦ w̄`,
`em (streamField Ψ) = flatFeatureO (streamFlat κ Ψ)`. -/
theorem em_streamField_odd {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
    (ho : ∀ w, Ψ (conj w) = -Ψ w) (κ : ℝ) [Fact (0 < κ)] :
    VK.em κ (VK.toVκ κ (streamField Ψ c₀ ξL h κ)) = flatFeatureO (streamFlat κ Ψ) := by
  rw [em_streamField_full h κ, flatFeatureO, flatOddExt_streamFlat ho]

end OddFeature

/-! ## 5. The separation streams' features, both parities -/

/-- Parity 'e': `em` of the separation stream field is `flatFeature` of its flat triple. -/
theorem sep_em_even (M : SepStress.Mesh) {c₀ : ℂ} {cs : ℕ → ℕ → ℂ} (h : SepBC M true c₀ cs) (κ : ℝ)
    [Fact (0 < κ)] :
    VK.em κ (VK.toVκ κ (streamField (sepPsi M true c₀ cs) c₀ (M.t₁ M.n₁) (sepPsi_streamHyp M h) κ)) =
      Stress.flatFeature (Stress.streamFlat κ (sepPsi M true c₀ cs)) :=
  Stress.em_streamField (sepPsi_streamHyp M h) (sepPsi_even M c₀ cs) κ

/-- Parity 'o': `em` of the separation stream field is `flatFeatureO` of its flat triple. -/
theorem sep_em_odd (M : SepStress.Mesh) {c₀ : ℂ} {cs : ℕ → ℕ → ℂ} (h : SepBC M false c₀ cs) (κ : ℝ)
    [Fact (0 < κ)] :
    VK.em κ (VK.toVκ κ (streamField (sepPsi M false c₀ cs) c₀ (M.t₁ M.n₁) (sepPsi_streamHyp M h) κ)) =
      Stress.flatFeatureO (Stress.streamFlat κ (sepPsi M false c₀ cs)) :=
  em_streamField_odd (sepPsi_streamHyp M h) (sepPsi_odd M h) κ

end SepStream
end Karman.Wake

#print axioms Karman.Wake.SepStream.oddFold_good1
#print axioms Karman.Wake.SepStream.sepPsi_streamHyp
#print axioms Karman.Wake.SepStream.sepPsi_even
#print axioms Karman.Wake.SepStream.sepPsi_odd
#print axioms Karman.Wake.SepStream.em_streamField_full
#print axioms Karman.Wake.SepStream.em_streamField_odd
#print axioms Karman.Wake.SepStream.sep_em_even
#print axioms Karman.Wake.SepStream.sep_em_odd
