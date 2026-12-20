import Karman.C0Basis1D
import Karman.TrialStream
import Karman.TrialData

/-! # The auxiliary fields H and Q of the stored trials

`notes/lean/trial-layer-spec.md`, Part D (item D2); programs: fb00dd7
`rigour/certificates/oscillation/tools/fem.py` (`local1`, `Fem.number`, even parity, `p = 7`) and `cert2.py`
(`shapes`). The one-dimensional C⁰ layer is `Karman.C0Basis1D`; the knots, the triangle wave `ρ` and the
regularity classes are those of `Karman.TrialStream` / `Karman.TrialAngular`.

* Index map (`hNum`, `qNum`; offset `N_ψ = 944917`, `Nb = 3217` radial and `Mb = 295` angular C⁰ dofs):
  `H(a, b) = x[N_ψ + a·295 + b]` for `a < 3216`, `b < 295`; `Q(a, b) = x[N_ψ + 948720 + a·293 + (b − 1)]` for
  `a < 3216`, `1 ≤ b ≤ 293`; every other `(a, b)` (outer node `a = 3216`; for `Q` the axes `b ∈ {0, 294}`) is
  constrained to `0`. The last `Q` entry is `x[2835924] = x[N − 1]`.
* Fields, in `w = ξ + iθ`: `auxSum c w = Σ_{a < 3217, b < 295} c a b · A⁰_a(max ξ 0) · B⁰_b(ρ θ)`, with
  `A⁰_a = basis0 bx 536 a`, `B⁰_b = basis0 θk 49 b`; `auxH x = auxSum (coefH x)`, `auxQ x = auxSum (coefQ x)`.
  For `ξ ≥ 0` this is the program's field; for `ξ < 0` (inside the disc, not used by the stress representation)
  the clamp `max ξ 0` extends it constantly in `ξ`, so that it is Lipschitz on all of ℂ.
* Proved: Lipschitz on ℂ (hence continuous), zero for `Re w ≥ ξ_L`, `2πi`-periodic and even (`w ↦ w̄`), `Q = 0`
  where `ρ(Im w) ∈ {0, π}`, and on every cell the local formula
  `Σ_{α,β<7} c(local0 i α, local0 j β) φ⁰_α((ξ − ξ_i)/h_i) φ⁰_β((ρθ − θ_j)/k_j)`.
-/

noncomputable section
namespace Karman.Wake.AuxFields
open Set Real
open Karman.Hermite1D Karman.TrialAngular Karman.C0Basis1D Karman.Wake.TrialStream

/-! ## The index map (`Fem.number`) -/

/-- Global number of the `H` dof `(a, b)`; `none` if constrained (outer node). -/
def hNum (a b : ℕ) : Option ℕ :=
  if a < 3216 ∧ b < 295 then some (944917 + a * 295 + b) else none

/-- Global number of the `Q` dof `(a, b)`; `none` if constrained (outer node, axes). -/
def qNum (a b : ℕ) : Option ℕ :=
  if a < 3216 ∧ 1 ≤ b ∧ b ≤ 293 then some (944917 + 948720 + a * 293 + (b - 1)) else none

-- Controls on the index map: first and last entries of each block, constrained dofs, the order
-- (`n` grows by `Mb = 295` resp. `Mb − 2 = 293` in `a`), and the last `Q` entry `N − 1 = 2835924`.
example : hNum 0 0 = some 944917 ∧ hNum 0 294 = some 945211 ∧ hNum 1 0 = some 945212 ∧
    hNum 3215 294 = some 1893636 ∧ hNum 3216 0 = none ∧ hNum 0 295 = none ∧
    qNum 0 1 = some 1893637 ∧ qNum 0 293 = some 1893929 ∧ qNum 1 1 = some 1893930 ∧
    qNum 3215 293 = some 2835924 ∧ qNum 0 0 = none ∧ qNum 7 294 = none ∧ qNum 3216 5 = none := by
  decide

-- The last `Q` entry is the last unknown: the archive has `N + 1 = 2835926` rows, row `N` the zero row.
example : qNum 3215 293 = some (TrialData.trialRows - 2) := by decide

-- Control that must fail: the last `Q` entry is not the zero row `N`.
example : qNum 3215 293 ≠ some 2835925 := by decide

theorem hNum_spec {a b n : ℕ} (h : hNum a b = some n) :
    a < 3216 ∧ b < 295 ∧ n = 944917 + a * 295 + b := by
  unfold hNum at h
  by_cases hab : a < 3216 ∧ b < 295
  · rw [if_pos hab] at h; cases h; exact ⟨hab.1, hab.2, rfl⟩
  · rw [if_neg hab] at h; cases h

theorem qNum_spec {a b n : ℕ} (h : qNum a b = some n) :
    a < 3216 ∧ 1 ≤ b ∧ b ≤ 293 ∧ n = 944917 + 948720 + a * 293 + (b - 1) := by
  unfold qNum at h
  by_cases hab : a < 3216 ∧ 1 ≤ b ∧ b ≤ 293
  · rw [if_pos hab] at h; cases h; exact ⟨hab.1, hab.2.1, hab.2.2, rfl⟩
  · rw [if_neg hab] at h; cases h

/-- The `H` block is `[N_ψ, N_ψ + 948720)`, the `Q` block `[N_ψ + 948720, N)`, `N = 2835925`. -/
theorem hNum_range {a b n : ℕ} (h : hNum a b = some n) : 944917 ≤ n ∧ n < 1893637 := by
  obtain ⟨h1, h2, rfl⟩ := hNum_spec h; omega

theorem qNum_range {a b n : ℕ} (h : qNum a b = some n) : 1893637 ≤ n ∧ n < 2835925 := by
  obtain ⟨h1, h2, h3, rfl⟩ := qNum_spec h; omega

theorem hNum_inj {a b a' b' n : ℕ} (h : hNum a b = some n) (h' : hNum a' b' = some n) :
    a = a' ∧ b = b' := by
  obtain ⟨-, h2, rfl⟩ := hNum_spec h
  obtain ⟨-, h2', e⟩ := hNum_spec h'
  omega

theorem qNum_inj {a b a' b' n : ℕ} (h : qNum a b = some n) (h' : qNum a' b' = some n) :
    a = a' ∧ b = b' := by
  obtain ⟨-, h2, h3, rfl⟩ := qNum_spec h
  obtain ⟨-, h2', h3', e⟩ := qNum_spec h'
  omega

/-- The coefficient of the `H` dof `(a, b)`: `x n` for `hNum a b = some n`, `0` if constrained. -/
def coefH (x : ℕ → ℂ) (a b : ℕ) : ℂ := (hNum a b).elim 0 x

/-- The coefficient of the `Q` dof `(a, b)`: `x n` for `qNum a b = some n`, `0` if constrained. -/
def coefQ (x : ℕ → ℂ) (a b : ℕ) : ℂ := (qNum a b).elim 0 x

theorem coefH_eq (x : ℕ → ℂ) {a b : ℕ} (ha : a < 3216) (hb : b < 295) :
    coefH x a b = x (944917 + a * 295 + b) := by
  simp [coefH, hNum, ha, hb]

theorem coefQ_eq (x : ℕ → ℂ) {a b : ℕ} (ha : a < 3216) (hb1 : 1 ≤ b) (hb2 : b ≤ 293) :
    coefQ x a b = x (944917 + 948720 + a * 293 + (b - 1)) := by
  simp [coefQ, qNum, ha, hb1, hb2]

theorem coefH_outer (x : ℕ → ℂ) (b : ℕ) : coefH x 3216 b = 0 := by simp [coefH, hNum]

theorem coefQ_outer (x : ℕ → ℂ) (b : ℕ) : coefQ x 3216 b = 0 := by simp [coefQ, qNum]

theorem coefQ_axis0 (x : ℕ → ℂ) (a : ℕ) : coefQ x a 0 = 0 := by simp [coefQ, qNum]

theorem coefQ_axisπ (x : ℕ → ℂ) (a : ℕ) : coefQ x a 294 = 0 := by simp [coefQ, qNum]

/-! ## The tensor sum -/

/-- Radial C⁰ function of dof `a`, clamped at the wall: `A⁰_a(max ξ 0)`. -/
def Ar (a : ℕ) (ξ : ℝ) : ℝ := basis0 bx 536 a (max ξ 0)

/-- Angular C⁰ function of dof `b` (on `[0, π]`). -/
def Bt (b : ℕ) : ℝ → ℝ := basis0 θk 49 b

/-- The tensor sum with coefficients `c a b`, a function of `w = ξ + iθ`. -/
def auxSum (c : ℕ → ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ a ∈ Finset.range 3217, ∑ b ∈ Finset.range 295, c a b * ((Ar a w.re * Bt b (rho w.im) : ℝ) : ℂ)

/-! ## Regularity -/

/-- `f : ℝ → ℝ` is bounded and `K`-Lipschitz (`K ≥ 0`). -/
def Good0 (f : ℝ → ℝ) : Prop :=
  ∃ M K : ℝ, 0 ≤ K ∧ (∀ x, |f x| ≤ M) ∧ ∀ x y, |f x - f y| ≤ K * |x - y|

/-- `F : ℂ → ℂ` is Lipschitz. -/
def LipC (F : ℂ → ℂ) : Prop := ∃ K : ℝ, ∀ w z, ‖F w - F z‖ ≤ K * ‖w - z‖

theorem LipC.lipschitzWith {F : ℂ → ℂ} (h : LipC F) : ∃ K : NNReal, LipschitzWith K F := by
  obtain ⟨K, hK⟩ := h
  exact ⟨Real.toNNReal K, LipschitzWith.of_dist_le' fun w z => by simpa [dist_eq_norm] using hK w z⟩

theorem lipC_const (c : ℂ) : LipC (fun _ => c) := ⟨0, fun w z => by simp⟩

theorem lipC_congr {F G : ℂ → ℂ} (h : LipC F) (e : ∀ w, G w = F w) : LipC G := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun w z => by rw [e, e]; exact hK w z⟩

theorem lipC_add {F G : ℂ → ℂ} (hF : LipC F) (hG : LipC G) : LipC (fun w => F w + G w) := by
  obtain ⟨K1, h1⟩ := hF
  obtain ⟨K2, h2⟩ := hG
  refine ⟨K1 + K2, fun w z => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h1 w z) (h2 w z))

theorem lipC_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i ∈ s, LipC (F i)) :
    LipC (fun w => ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lipC_const 0
  | insert a s ha ih =>
    have e : (fun w => ∑ i ∈ insert a s, F i w) = fun w => F a w + ∑ i ∈ s, F i w := by
      funext w; rw [Finset.sum_insert ha]
    rw [e]
    exact lipC_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `c f(Re w) g(Im w)` is Lipschitz for bounded Lipschitz `f`, `g`. -/
theorem lipC_tensor {f g : ℝ → ℝ} (hf : Good0 f) (hg : Good0 g) (c : ℂ) :
    LipC (fun w => c * ((f w.re * g w.im : ℝ) : ℂ)) := by
  obtain ⟨Mf, Kf, hKf, hMf, hLf⟩ := hf
  obtain ⟨Mg, Kg, hKg, hMg, hLg⟩ := hg
  have nMf : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  refine ⟨‖c‖ * (Kf * Mg + Mf * Kg), fun w z => ?_⟩
  have hre : |w.re - z.re| ≤ ‖w - z‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have him : |w.im - z.im| ≤ ‖w - z‖ := by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have key : |f w.re * g w.im - f z.re * g z.im| ≤ (Kf * Mg + Mf * Kg) * ‖w - z‖ := by
    have e : f w.re * g w.im - f z.re * g z.im =
        (f w.re - f z.re) * g w.im + f z.re * (g w.im - g z.im) := by ring
    rw [e]
    calc |(f w.re - f z.re) * g w.im + f z.re * (g w.im - g z.im)|
        ≤ |(f w.re - f z.re) * g w.im| + |f z.re * (g w.im - g z.im)| := abs_add_le _ _
      _ = |f w.re - f z.re| * |g w.im| + |f z.re| * |g w.im - g z.im| := by rw [abs_mul, abs_mul]
      _ ≤ (Kf * ‖w - z‖) * Mg + Mf * (Kg * ‖w - z‖) :=
          add_le_add
            (mul_le_mul ((hLf _ _).trans (mul_le_mul_of_nonneg_left hre hKf)) (hMg _) (abs_nonneg _)
              (mul_nonneg hKf (norm_nonneg _)))
            (mul_le_mul (hMf _) ((hLg _ _).trans (mul_le_mul_of_nonneg_left him hKg)) (abs_nonneg _) nMf)
      _ = (Kf * Mg + Mf * Kg) * ‖w - z‖ := by ring
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (norm_nonneg _)

/-- The triangle wave is 1-Lipschitz. -/
theorem rho_le_abs (s : ℝ) : rho s ≤ |s| := by
  by_cases h : |s| ≤ π
  · rw [rho_eq_abs (abs_le.1 h).1 (abs_le.1 h).2]
  · exact (rho_mem s).2.trans (not_le.mp h).le

theorem rho_sub_int (θ : ℝ) (k : ℤ) : rho (θ - k * (2 * π)) = rho θ := by
  simp only [rho, cos_sub_int_mul_two_pi]

theorem rho_lip (x y : ℝ) : |rho x - rho y| ≤ |x - y| := by
  have half : ∀ x y : ℝ, rho x - rho y ≤ |x - y| := fun x y => by
    have hp : 0 < 2 * π := by positivity
    have h1 : ((⌊(y + π) / (2 * π)⌋ : ℤ) : ℝ) * (2 * π) ≤ y + π :=
      (le_div_iff₀ hp).1 (Int.floor_le _)
    have h2 : y + π < (((⌊(y + π) / (2 * π)⌋ : ℤ) : ℝ) + 1) * (2 * π) :=
      (div_lt_iff₀ hp).1 (Int.lt_floor_add_one _)
    generalize ⌊(y + π) / (2 * π)⌋ = k at h1 h2
    have hy : rho y = |y - k * (2 * π)| := by
      rw [← rho_sub_int y k]; exact rho_eq_abs (by linarith) (by linarith)
    have hx : rho x ≤ |x - k * (2 * π)| := by
      rw [← rho_sub_int x k]; exact rho_le_abs _
    have := abs_sub_le x y (k * (2 * π))
    linarith
  exact abs_sub_le_iff.2 ⟨half x y, by rw [abs_sub_comm]; exact half y x⟩

/-- A function Lipschitz on `[t0, ∞)` and zero on `[t1, ∞)`, clamped at `t0`, is `Good0`. -/
theorem good0_clamp {f : ℝ → ℝ} {K t0 t1 : ℝ} (hK : 0 ≤ K) (hL : LipOn K f (Ici t0)) (h01 : t0 ≤ t1)
    (hz : ∀ x, t1 ≤ x → f x = 0) : Good0 (fun x => f (max x t0)) := by
  refine ⟨K * (t1 - t0), K, hK, fun x => ?_, fun x y => ?_⟩
  · have hu : t0 ≤ max x t0 := le_max_right _ _
    have hu1 : t1 ≤ max (max x t0) t1 := le_max_right _ _
    have h := hL (max x t0) hu (max (max x t0) t1) (show t0 ≤ _ from h01.trans hu1)
    rw [hz _ hu1, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    rcases le_total (max x t0) t1 with h' | h'
    · rw [max_eq_right h', abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left h', sub_self, abs_zero]; linarith
  · exact (hL _ (show t0 ≤ max x t0 from le_max_right _ _) _ (show t0 ≤ max y t0 from le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y t0) hK)

/-- A function Lipschitz on `[0, π]`, folded by the triangle wave, is `Good0`. -/
theorem good0_fold {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hL : LipOn K g (Icc 0 π)) :
    Good0 (fun θ => g (rho θ)) := by
  refine ⟨|g 0| + K * π, K, hK, fun θ => ?_, fun x y => ?_⟩
  · have h := hL (rho θ) (rho_mem θ) 0 ⟨le_rfl, pi_pos.le⟩
    rw [sub_zero, abs_of_nonneg (rho_mem θ).1] at h
    have h2 : K * rho θ ≤ K * π := mul_le_mul_of_nonneg_left (rho_mem θ).2 hK
    have h3 := abs_sub_abs_le_abs_sub (g (rho θ)) (g 0)
    show |g (rho θ)| ≤ |g 0| + K * π
    linarith
  · exact (hL _ (rho_mem x) _ (rho_mem y)).trans (mul_le_mul_of_nonneg_left (rho_lip x y) hK)

theorem ξL_nonneg : 0 ≤ ξL := by
  have := t_mono bx_strict (Nat.zero_le 536) le_rfl
  rw [bx_zero] at this
  exact this

theorem good0_Ar {a : ℕ} (ha : a < 3216) : Good0 (Ar a) := by
  have hL := basis0_lip_Ici bx_strict (by norm_num) (show a < 6 * 536 by omega)
  rw [bx_zero] at hL
  exact good0_clamp (lip0_nonneg bx a) hL ξL_nonneg fun x hx =>
    basis0_zero_right bx_strict (by norm_num) le_rfl (show a < 6 * 536 by omega) hx

theorem good0_Bt {b : ℕ} (hb : b < 295) : Good0 (fun θ => Bt b (rho θ)) := by
  have hL := basis0_lip_Icc θk_strict (by norm_num) (show b ≤ 6 * 49 by omega)
  rw [θk_zero, θk_last] at hL
  exact good0_fold (lip0_nonneg θk b) hL

/-! ## The properties of the tensor sum -/

section Props
variable (c : ℕ → ℕ → ℂ)

theorem auxSum_lipC (hc : ∀ b, c 3216 b = 0) : LipC (auxSum c) := by
  unfold auxSum
  refine lipC_sum _ _ fun a ha => lipC_sum _ _ fun b hb => ?_
  have hb' : b < 295 := Finset.mem_range.1 hb
  rcases (show a < 3216 ∨ a = 3216 by have := Finset.mem_range.1 ha; omega) with ha' | rfl
  · exact lipC_tensor (f := Ar a) (g := fun θ => Bt b (rho θ)) (good0_Ar ha') (good0_Bt hb') (c a b)
  · exact lipC_congr (lipC_const 0) fun w => by simp [hc]

theorem auxSum_far (hc : ∀ b, c 3216 b = 0) {w : ℂ} (hw : ξL ≤ w.re) : auxSum c w = 0 := by
  unfold auxSum
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
  rcases (show a < 3216 ∨ a = 3216 by have := Finset.mem_range.1 ha; omega) with ha' | rfl
  · have hA : Ar a w.re = 0 := by
      rw [Ar, max_eq_left (ξL_nonneg.trans hw)]
      exact basis0_zero_right bx_strict (by norm_num) le_rfl (show a < 6 * 536 by omega) hw
    rw [hA]; simp
  · rw [hc]; simp

theorem auxSum_periodic (w : ℂ) : auxSum c (w + 2 * Real.pi * Complex.I) = auxSum c w := by
  have hre : (w + 2 * (Real.pi : ℂ) * Complex.I).re = w.re := by simp
  have him : (w + 2 * (Real.pi : ℂ) * Complex.I).im = w.im + 2 * Real.pi := by simp
  rw [auxSum, auxSum, hre, him, rho_add_two_pi]

theorem auxSum_even (w : ℂ) : auxSum c (starRingEnd ℂ w) = auxSum c w := by
  rw [auxSum, auxSum, Complex.conj_re, Complex.conj_im, rho_neg]

theorem auxSum_axis (h0 : ∀ a, c a 0 = 0) (hπ : ∀ a, c a 294 = 0) {w : ℂ}
    (hw : rho w.im = 0 ∨ rho w.im = π) : auxSum c w = 0 := by
  have hB : ∀ b < 295, b ≠ 0 → b ≠ 294 → Bt b (rho w.im) = 0 := fun b hb h1 h2 => by
    rcases hw with e | e
    · have := basis0_at_knot θk_strict (by norm_num) (show b ≤ 6 * 49 by omega) (Nat.zero_le 49)
        (show b ≠ 6 * 0 by omega)
      rw [θk_zero] at this
      rw [e]; exact this
    · have := basis0_at_knot θk_strict (by norm_num) (show b ≤ 6 * 49 by omega) le_rfl
        (show b ≠ 6 * 49 by omega)
      rw [θk_last] at this
      rw [e]; exact this
  unfold auxSum
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  by_cases e0 : b = 0
  · subst e0; rw [h0]; simp
  by_cases eπ : b = 294
  · subst eπ; rw [hπ]; simp
  rw [hB b hb' e0 eπ]; simp

/-- On the cell `[ξ_i, ξ_{i+1}] × [θ_j, θ_{j+1}]` (in `ξ = Re w` and `ρ(Im w)`), the local formula. -/
theorem auxSum_cell {i j : ℕ} (hi : i < 536) (hj : j < 49) {w : ℂ}
    (hξ : w.re ∈ Icc (bx i) (bx (i + 1))) (hφ : rho w.im ∈ Icc (θk j) (θk (j + 1))) :
    auxSum c w = ∑ α ∈ Finset.range 7, ∑ β ∈ Finset.range 7,
      c (local0 i α) (local0 j β) *
        ((shape0 α ((w.re - bx i) / hk bx i) * shape0 β ((rho w.im - θk j) / hk θk j) : ℝ) : ℂ) := by
  have h0 : 0 ≤ w.re := by
    have := t_mono bx_strict (Nat.zero_le i) (show i ≤ 536 by omega)
    rw [bx_zero] at this
    exact this.trans hξ.1
  have hA : ∀ a, Ar a w.re = basis0 bx 536 a w.re := fun a => by rw [Ar, max_eq_left h0]
  have inner : ∀ a, ∑ b ∈ Finset.range 295, c a b * ((Ar a w.re * Bt b (rho w.im) : ℝ) : ℂ) =
      ∑ β ∈ Finset.range 7, c a (local0 j β) * ((Ar a w.re * Bt (local0 j β) (rho w.im) : ℝ) : ℂ) :=
    fun a => sum_local0 _ (by omega) fun b hb hoff => by
      rw [Bt, basis0_off_cell θk_strict (by norm_num) (show b ≤ 6 * 49 by omega) hj hoff hφ]; simp
  have outer : ∀ a < 3217, (a < 6 * i ∨ 6 * i + 7 ≤ a) →
      ∑ β ∈ Finset.range 7, c a (local0 j β) * ((Ar a w.re * Bt (local0 j β) (rho w.im) : ℝ) : ℂ) = 0 :=
    fun a ha hoff => Finset.sum_eq_zero fun β _ => by
      rw [hA, basis0_off_cell bx_strict (by norm_num) (show a ≤ 6 * 536 by omega) hi hoff hξ]; simp
  rw [auxSum, Finset.sum_congr rfl fun a _ => inner a, sum_local0 _ (show 6 * i + 7 ≤ 3217 by omega) outer]
  refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => ?_
  rw [hA, Bt, basis0_local bx_strict hi (Finset.mem_range.1 hα) hξ,
    basis0_local θk_strict hj (Finset.mem_range.1 hβ) hφ]

end Props

end Karman.Wake.AuxFields

namespace Karman.Wake
open Set Real Karman.Hermite1D Karman.TrialAngular Karman.C0Basis1D TrialStream AuxFields

/-- The auxiliary field `H` of the coefficient vector `x` (Part D), a function of `w = ξ + iθ`. -/
def auxH (x : ℕ → ℂ) : ℂ → ℂ := auxSum (coefH x)

/-- The auxiliary field `Q` of the coefficient vector `x` (Part D), a function of `w = ξ + iθ`. -/
def auxQ (x : ℕ → ℂ) : ℂ → ℂ := auxSum (coefQ x)

/-- `H` and `Q` of the stored trial `(k, j)` of the pinned archive. -/
def archiveH (A : TrialData.TrialArchive) (k : Fin 2) (j : Fin 6) : ℂ → ℂ := auxH (A.coeff k j)
def archiveQ (A : TrialData.TrialArchive) (k : Fin 2) (j : Fin 6) : ℂ → ℂ := auxQ (A.coeff k j)

theorem auxH_lipschitz (x : ℕ → ℂ) : ∃ K : NNReal, LipschitzWith K (auxH x) :=
  (auxSum_lipC _ (coefH_outer x)).lipschitzWith

theorem auxQ_lipschitz (x : ℕ → ℂ) : ∃ K : NNReal, LipschitzWith K (auxQ x) :=
  (auxSum_lipC _ (coefQ_outer x)).lipschitzWith

theorem auxH_continuous (x : ℕ → ℂ) : Continuous (auxH x) := by
  obtain ⟨K, h⟩ := auxH_lipschitz x; exact h.continuous

theorem auxQ_continuous (x : ℕ → ℂ) : Continuous (auxQ x) := by
  obtain ⟨K, h⟩ := auxQ_lipschitz x; exact h.continuous

theorem auxH_far (x : ℕ → ℂ) {w : ℂ} (hw : ξL ≤ w.re) : auxH x w = 0 :=
  auxSum_far _ (coefH_outer x) hw

theorem auxQ_far (x : ℕ → ℂ) {w : ℂ} (hw : ξL ≤ w.re) : auxQ x w = 0 :=
  auxSum_far _ (coefQ_outer x) hw

theorem auxH_periodic (x : ℕ → ℂ) (w : ℂ) : auxH x (w + 2 * Real.pi * Complex.I) = auxH x w :=
  auxSum_periodic _ w

theorem auxQ_periodic (x : ℕ → ℂ) (w : ℂ) : auxQ x (w + 2 * Real.pi * Complex.I) = auxQ x w :=
  auxSum_periodic _ w

theorem auxH_even (x : ℕ → ℂ) (w : ℂ) : auxH x (starRingEnd ℂ w) = auxH x w := auxSum_even _ w

theorem auxQ_even (x : ℕ → ℂ) (w : ℂ) : auxQ x (starRingEnd ℂ w) = auxQ x w := auxSum_even _ w

/-- `Q` vanishes on the axes `ρ(Im w) ∈ {0, π}` (even parity: the angular end dofs of `Q` are constrained). -/
theorem auxQ_axis (x : ℕ → ℂ) {w : ℂ} (hw : rho w.im = 0 ∨ rho w.im = π) : auxQ x w = 0 :=
  auxSum_axis _ (coefQ_axis0 x) (coefQ_axisπ x) hw

/-- On each cell, `H` is the local formula of `Fem.number`/`local1` with the coefficients `coefH`. -/
theorem auxH_cell (x : ℕ → ℂ) {i j : ℕ} (hi : i < 536) (hj : j < 49) {w : ℂ}
    (hξ : w.re ∈ Icc (bx i) (bx (i + 1))) (hφ : rho w.im ∈ Icc (θk j) (θk (j + 1))) :
    auxH x w = ∑ α ∈ Finset.range 7, ∑ β ∈ Finset.range 7,
      coefH x (local0 i α) (local0 j β) *
        ((shape0 α ((w.re - bx i) / hk bx i) * shape0 β ((rho w.im - θk j) / hk θk j) : ℝ) : ℂ) :=
  auxSum_cell _ hi hj hξ hφ

/-- On each cell, `Q` is the local formula with the coefficients `coefQ`. -/
theorem auxQ_cell (x : ℕ → ℂ) {i j : ℕ} (hi : i < 536) (hj : j < 49) {w : ℂ}
    (hξ : w.re ∈ Icc (bx i) (bx (i + 1))) (hφ : rho w.im ∈ Icc (θk j) (θk (j + 1))) :
    auxQ x w = ∑ α ∈ Finset.range 7, ∑ β ∈ Finset.range 7,
      coefQ x (local0 i α) (local0 j β) *
        ((shape0 α ((w.re - bx i) / hk bx i) * shape0 β ((rho w.im - θk j) / hk θk j) : ℝ) : ℂ) :=
  auxSum_cell _ hi hj hξ hφ

end Karman.Wake

#print axioms Karman.Wake.auxH_lipschitz
#print axioms Karman.Wake.auxQ_lipschitz
#print axioms Karman.Wake.auxH_far
#print axioms Karman.Wake.auxQ_far
#print axioms Karman.Wake.auxQ_axis
#print axioms Karman.Wake.auxH_periodic
#print axioms Karman.Wake.auxH_even
#print axioms Karman.Wake.auxH_cell
#print axioms Karman.Wake.auxQ_cell
#print axioms Karman.Wake.AuxFields.hNum_inj
#print axioms Karman.Wake.AuxFields.qNum_inj
