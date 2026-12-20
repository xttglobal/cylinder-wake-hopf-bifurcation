import Karman.HQGeneral

/-! # The stress fields of the separation certificates (factorisation FS2, hypotheses discharged)

`notes/lean/factorisation-spec.md` §§2, 5–7; shapes and boundary conditions `notes/lean/factorisation/channels.md` §2.

* `Mesh`: a knot pair, ξ-knots `0 = t₁ 0 < … < t₁ n₁` and θ-knots `0 = t₂ 0 < … < t₂ n₂ = π` (true angles), `n₁, n₂ ≥ 1`.
* `hField M c ξ θ = Σ_{a ≤ 6n₁} Σ_{b ≤ 6n₂} c a b · basis0 t₁ n₁ a ξ · basis0 t₂ n₂ b θ`: the program's stress field
  (p = 7: the C⁰ shapes 1−t, t, 4t(1−t)P̃ₙ, n ≤ 4 of `C0Basis1D`) on the half strip.
* `ext M c w = hField M c (max (Re w) 0) (ρ (Im w))`, `ρ θ = arccos (cos θ)` (= |θ| on [−π, π], even, 2π-periodic):
  the field on ℂ, extended constantly in ξ into the disc (ξ < 0, never read) and by the fold in θ.
  This is the jet lane's `AuxFields.auxSum` construction on an arbitrary mesh.
* Boundary conditions as hypotheses on `c`: `OuterBC` (c (6n₁) b = 0: zero at ξ = t₁ n₁), `AxisBC`
  (c a 0 = c a (6n₂) = 0: zero at θ = 0, π). No wall condition.
* Proved: `ext_lipschitz`, `ext_far` (under `OuterBC`), `ext_periodic`, `ext_even`, `ext_axis` (under `AxisBC`),
  `ext_pt` (agreement with `hField` on the half strip); `fl2_even`, `fl2_odd` (the L² hypotheses of
  `Stress.hq_orth_k` and `Stress.hq_orth_odd_k`); `sep_orth_even`, `sep_orth_odd` (the orthogonality, κ > 0).
* The L² step does not use `Stress.Good` (tied to the jet radius `TrialStream.ξL`): `BddFar L g` (measurable,
  bounded on ξ > 0, zero for ξ > L) with `fl2Full_of` for an arbitrary radius L.

Control: `controls/SepStressFail.lean`.
-/

noncomputable section
namespace Karman.Wake
namespace SepStress
open MeasureTheory Set Filter
open scoped ComplexConjugate Real NNReal Topology
open Karman.Hermite1D Karman.C0Basis1D AuxFields Stress

/-! ## 1. The mesh, the field and its extension -/

/-- A knot pair of a separation mesh: ξ-knots `t₁` with `n₁` cells from `0`, θ-knots `t₂` with `n₂` cells
from `0` to `π`. -/
structure Mesh where
  t₁ : ℕ → ℝ
  n₁ : ℕ
  t₂ : ℕ → ℝ
  n₂ : ℕ
  pos₁ : 0 < n₁
  pos₂ : 0 < n₂
  mono₁ : ∀ j < n₁, t₁ j < t₁ (j + 1)
  mono₂ : ∀ j < n₂, t₂ j < t₂ (j + 1)
  zero₁ : t₁ 0 = 0
  zero₂ : t₂ 0 = 0
  last₂ : t₂ n₂ = π

variable (M : Mesh)

/-- The half-strip stress field of the coefficients `c`. -/
def hField (c : ℕ → ℕ → ℂ) (ξ θ : ℝ) : ℂ :=
  ∑ a ∈ Finset.range (6 * M.n₁ + 1), ∑ b ∈ Finset.range (6 * M.n₂ + 1),
    c a b * ((basis0 M.t₁ M.n₁ a ξ * basis0 M.t₂ M.n₂ b θ : ℝ) : ℂ)

/-- The field on ℂ: clamp `max (Re w) 0`, fold `ρ (Im w)`. -/
def ext (c : ℕ → ℕ → ℂ) (w : ℂ) : ℂ := hField M c (max w.re 0) (TrialAngular.rho w.im)

/-- Zero at the outer radius. -/
def OuterBC (c : ℕ → ℕ → ℂ) : Prop := ∀ b, c (6 * M.n₁) b = 0

/-- Zero on the axis θ = 0, π. -/
def AxisBC (c : ℕ → ℕ → ℂ) : Prop := ∀ a, c a 0 = 0 ∧ c a (6 * M.n₂) = 0

/-- The outer radius `t₁ n₁`. -/
abbrev ξmax : ℝ := M.t₁ M.n₁

lemma ξmax_nonneg : 0 ≤ ξmax M := by
  have := t_mono M.mono₁ (Nat.zero_le M.n₁) le_rfl
  rw [M.zero₁] at this
  exact this

lemma good0_r {a : ℕ} (ha : a < 6 * M.n₁) : Good0 (fun x => basis0 M.t₁ M.n₁ a (max x 0)) := by
  have hL := basis0_lip_Ici M.mono₁ M.pos₁ ha
  rw [M.zero₁] at hL
  exact good0_clamp (lip0_nonneg M.t₁ a) hL (ξmax_nonneg M) fun x hx =>
    basis0_zero_right M.mono₁ M.pos₁ le_rfl ha hx

lemma good0_t {b : ℕ} (hb : b ≤ 6 * M.n₂) :
    Good0 (fun θ => basis0 M.t₂ M.n₂ b (TrialAngular.rho θ)) := by
  have hL := basis0_lip_Icc M.mono₂ M.pos₂ hb
  rw [M.zero₂, M.last₂] at hL
  exact good0_fold (lip0_nonneg M.t₂ b) hL

/-! ## 2. The properties of the extension -/

theorem ext_lipC {c : ℕ → ℕ → ℂ} (hc : OuterBC M c) : LipC (ext M c) := by
  have e : ext M c = fun w => ∑ a ∈ Finset.range (6 * M.n₁ + 1), ∑ b ∈ Finset.range (6 * M.n₂ + 1),
      c a b * ((basis0 M.t₁ M.n₁ a (max w.re 0) * basis0 M.t₂ M.n₂ b (TrialAngular.rho w.im) : ℝ) : ℂ) :=
    rfl
  rw [e]
  refine lipC_sum _ _ fun a ha => lipC_sum _ _ fun b hb => ?_
  have hb' : b ≤ 6 * M.n₂ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  rcases (show a < 6 * M.n₁ ∨ a = 6 * M.n₁ by have := Finset.mem_range.1 ha; omega) with ha' | rfl
  · exact lipC_tensor (f := fun x => basis0 M.t₁ M.n₁ a (max x 0))
      (g := fun θ => basis0 M.t₂ M.n₂ b (TrialAngular.rho θ)) (good0_r M ha') (good0_t M hb') (c a b)
  · exact lipC_congr (lipC_const 0) fun w => by simp [hc b]

/-- **Lipschitz on ℂ** (outer condition). -/
theorem ext_lipschitz {c : ℕ → ℕ → ℂ} (hc : OuterBC M c) : ∃ K : ℝ≥0, LipschitzWith K (ext M c) :=
  (ext_lipC M hc).lipschitzWith

/-- **Zero beyond the outer radius** (outer condition). -/
theorem ext_far {c : ℕ → ℕ → ℂ} (hc : OuterBC M c) {w : ℂ} (hw : ξmax M ≤ w.re) : ext M c w = 0 := by
  unfold ext hField
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
  rcases (show a < 6 * M.n₁ ∨ a = 6 * M.n₁ by have := Finset.mem_range.1 ha; omega) with ha' | rfl
  · rw [max_eq_left ((ξmax_nonneg M).trans hw), basis0_zero_right M.mono₁ M.pos₁ le_rfl ha' hw]
    simp
  · rw [hc]; simp

/-- **`2πi`-periodic.** -/
theorem ext_periodic (c : ℕ → ℕ → ℂ) (w : ℂ) : ext M c (w + 2 * π * Complex.I) = ext M c w := by
  have hre : (w + 2 * (π : ℂ) * Complex.I).re = w.re := by simp
  have him : (w + 2 * (π : ℂ) * Complex.I).im = w.im + 2 * π := by simp
  rw [ext, ext, hre, him, TrialAngular.rho_add_two_pi]

/-- **Even** (`w ↦ w̄`). -/
theorem ext_even (c : ℕ → ℕ → ℂ) (w : ℂ) : ext M c (conj w) = ext M c w := by
  rw [ext, ext, Complex.conj_re, Complex.conj_im, TrialAngular.rho_neg]

/-- **Zero on the axis** `sin (Im w) = 0` (axis condition). -/
theorem ext_axis {c : ℕ → ℕ → ℂ} (hc : AxisBC M c) {w : ℂ} (hw : Real.sin w.im = 0) : ext M c w = 0 := by
  have hr := Stress.rho_of_sin hw
  have hB : ∀ b ≤ 6 * M.n₂, b ≠ 0 → b ≠ 6 * M.n₂ →
      basis0 M.t₂ M.n₂ b (TrialAngular.rho w.im) = 0 := fun b hb h1 h2 => by
    rcases hr with e | e
    · have := basis0_at_knot M.mono₂ M.pos₂ hb (Nat.zero_le M.n₂) (show b ≠ 6 * 0 by omega)
      rw [M.zero₂] at this
      rw [e]; exact this
    · have := basis0_at_knot M.mono₂ M.pos₂ hb le_rfl h2
      rw [M.last₂] at this
      rw [e]; exact this
  unfold ext hField
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
  have hb' : b ≤ 6 * M.n₂ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  by_cases e0 : b = 0
  · subst e0; rw [(hc a).1]; simp
  by_cases eπ : b = 6 * M.n₂
  · rw [eπ, (hc a).2]; simp
  rw [hB b hb' e0 eπ]; simp

/-- **On the half strip the extension is the program's field.** -/
theorem ext_pt (c : ℕ → ℕ → ℂ) {ξ θ : ℝ} (hξ : 0 ≤ ξ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    ext M c (pt ξ θ) = hField M c ξ θ := by
  rw [ext, pt_re, pt_im', max_eq_left hξ,
    TrialAngular.rho_eq_abs (by linarith [Real.pi_pos]) hθπ, abs_of_nonneg hθ0]

/-! ## 3. Square integrability for an arbitrary radius -/

/-- Measurable, bounded on `ξ > 0`, zero for `ξ > L`. -/
structure BddFar (L : ℝ) (g : ℝ → ℝ → ℂ) : Prop where
  meas : Measurable (fun p : ℝ × ℝ => g p.1 p.2)
  bdd : ∃ C, 0 ≤ C ∧ ∀ ξ θ, 0 < ξ → ‖g ξ θ‖ ≤ C
  far : ∀ ξ θ, L < ξ → g ξ θ = 0

section Closure
variable {L : ℝ} {f g : ℝ → ℝ → ℂ}

lemma BddFar.add (hf : BddFar L f) (hg : BddFar L g) : BddFar L (fun ξ θ => f ξ θ + g ξ θ) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd
  obtain ⟨D, hD0, hD⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, ⟨C + D, add_nonneg hC0 hD0, fun ξ θ h =>
    (norm_add_le _ _).trans (add_le_add (hC ξ θ h) (hD ξ θ h))⟩,
    fun ξ θ h => by simp [hf.far ξ θ h, hg.far ξ θ h]⟩

lemma BddFar.sub (hf : BddFar L f) (hg : BddFar L g) : BddFar L (fun ξ θ => f ξ θ - g ξ θ) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd
  obtain ⟨D, hD0, hD⟩ := hg.bdd
  exact ⟨hf.meas.sub hg.meas, ⟨C + D, add_nonneg hC0 hD0, fun ξ θ h =>
    (norm_sub_le _ _).trans (add_le_add (hC ξ θ h) (hD ξ θ h))⟩,
    fun ξ θ h => by simp [hf.far ξ θ h, hg.far ξ θ h]⟩

lemma BddFar.const_mul (k : ℂ) (hf : BddFar L f) : BddFar L (fun ξ θ => k * f ξ θ) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd
  exact ⟨measurable_const.mul hf.meas, ⟨‖k‖ * C, mul_nonneg (norm_nonneg _) hC0, fun ξ θ h => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC ξ θ h) (norm_nonneg _)⟩,
    fun ξ θ h => by simp [hf.far ξ θ h]⟩

lemma BddFar.fold (hf : BddFar L f) : BddFar L (fun ξ θ => f ξ |θ|) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd
  exact ⟨hf.meas.comp (measurable_fst.prodMk (continuous_abs.measurable.comp measurable_snd)),
    ⟨C, hC0, fun ξ θ h => hC ξ |θ| h⟩, fun ξ θ h => hf.far ξ |θ| h⟩

lemma measurable_sgnR : Measurable sgnR := by
  show Measurable (fun θ : ℝ => if θ < 0 then (-1 : ℂ) else 1)
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

lemma norm_sgnR (θ : ℝ) : ‖sgnR θ‖ = 1 := by
  unfold sgnR; split_ifs <;> simp

lemma BddFar.sgn (hf : BddFar L f) : BddFar L (fun ξ θ => sgnR θ * f ξ θ) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd
  exact ⟨(measurable_sgnR.comp measurable_snd).mul hf.meas, ⟨C, hC0, fun ξ θ h => by
    rw [norm_mul, norm_sgnR, one_mul]; exact hC ξ θ h⟩, fun ξ θ h => by rw [hf.far ξ θ h, mul_zero]⟩

lemma bddFar_evenExt {F : Flat} (h : ∀ s, BddFar L (F s)) : ∀ s, BddFar L (flatEvenExt F s) := by
  intro s
  fin_cases s
  · exact (h 0).fold
  · exact (h 1).fold
  · exact (h 2).fold.sgn

lemma bddFar_oddExt {F : Flat} (h : ∀ s, BddFar L (F s)) : ∀ s, BddFar L (flatOddExt F s) := by
  intro s
  fin_cases s
  · exact (h 0).fold.sgn
  · exact (h 1).fold.sgn
  · exact (h 2).fold

end Closure

/-- `memLp_of_supp` (StressL2) at an arbitrary radius `e^L`. -/
lemma memLp_supp {E : Type*} [NormedAddCommGroup E] (L : ℝ) (f : Point → E)
    (hf : AEStronglyMeasurable f dx) (C : ℝ) (hb : ∀ᵐ x ∂dx, ‖f x‖ ≤ C)
    (hs : ∀ x ∈ Ω, Real.exp L < radius x → f x = 0) : MemLp f 2 dx := by
  set S := Metric.closedBall (0 : Point) (Real.exp L)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hfS : f =ᵐ[dx] S.indicator f := by
    filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet] with x hx
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
    · have h' : Real.exp L < ‖x‖ := by
        simpa [S, Metric.mem_closedBall, dist_zero_right] using h
      rw [hs x hx (h'.trans_le (norm_le_radius x))]
      simp [Set.indicator, h]
  refine (memLp_congr_ae hfS).2 ((memLp_indicator_iff_restrict hS).2 ?_)
  haveI : IsFiniteMeasure (dx.restrict S) := isFiniteMeasure_restrict.2
    (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le Ω S) measure_closedBall_lt_top))
  exact MemLp.of_bound hf.restrict C (ae_restrict_of_ae hb)

lemma lp_far_L {x : Point} (hx : x ∈ Ω) {L : ℝ} (h : Real.exp L < radius x) : L < (lp x).re := by
  have hr : 1 < radius x := hx
  rw [Stress.lp, Complex.log_re, norm_toC]
  exact (Real.lt_log_iff_exp_lt (by linarith)).2 h

lemma comp_le2 (P Q a b : ℂ) (C₁ C₂ : ℝ) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (ha : ‖a‖ ≤ C₁)
    (hb : ‖b‖ ≤ C₂) : ‖P * a + Q * b‖ ≤ C₁ + C₂ := by
  calc ‖P * a + Q * b‖ ≤ ‖P‖ * ‖a‖ + ‖Q‖ * ‖b‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ 1 * C₁ + 1 * C₂ := add_le_add (mul_le_mul hP ha (norm_nonneg _) zero_le_one)
        (mul_le_mul hQ hb (norm_nonneg _) zero_le_one)
    _ = C₁ + C₂ := by ring

/-- **A full-strip triple with `BddFar` slots has both representatives in L²(Ω).** -/
theorem fl2Full_of {L : ℝ} {F : Flat} (h : ∀ s, BddFar L (F s)) : FL2Full F := by
  have hpt : Measurable (fun x : Point => ((lp x).re, (lp x).im)) :=
    (Complex.measurable_re.comp measurable_lp).prodMk (Complex.measurable_im.comp measurable_lp)
  have hm : ∀ s, Measurable (fun x : Point => F s (lp x).re (lp x).im) := fun s => (h s).meas.comp hpt
  obtain ⟨C₀, -, hC₀⟩ := (h 0).bdd
  obtain ⟨C₁, -, hC₁⟩ := (h 1).bdd
  obtain ⟨C₂, -, hC₂⟩ := (h 2).bdd
  have hΩ : ∀ᵐ x ∂dx, x ∈ Ω := ae_restrict_mem VK.isOpen_Ω.measurableSet
  refine ⟨?_, ?_⟩
  · refine memLp_supp L _ ?_ (‖c2‖ * C₀) ?_ (fun x hx hr => ?_)
    · exact ((measurable_const.mul (Complex.measurable_ofReal.comp
        (toC.continuous.norm.measurable.inv))).mul (hm 0)).aestronglyMeasurable
    · filter_upwards [hΩ] with x hx
      have hr : ‖((‖toC x‖⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, norm_inv, norm_norm, ← norm_inv]; exact norm_inv_le hx
      have h0 := hC₀ _ (lp x).im (lp_facts hx).1
      simp only [curlFnFull, norm_mul, norm_neg]
      calc ‖c2‖ * ‖((‖toC x‖⁻¹ : ℝ) : ℂ)‖ * ‖F 0 (lp x).re (lp x).im‖ ≤ ‖c2‖ * 1 * C₀ := by
            gcongr
        _ = ‖c2‖ * C₀ := by ring
    · simp [curlFnFull, (h 0).far _ _ (lp_far_L hx hr)]
  · have hre : Measurable (fun x : Point => (((toC x)⁻¹.re : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp (Complex.measurable_re.comp (toC.continuous.measurable.inv))
    have him : Measurable (fun x : Point => (((toC x)⁻¹.im : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp (Complex.measurable_im.comp (toC.continuous.measurable.inv))
    have ma : AEMeasurable (fun x : Point => c2 * (-(((toC x)⁻¹.im : ℝ) : ℂ) * F 1 (lp x).re (lp x).im +
        (((toC x)⁻¹.re : ℝ) : ℂ) * F 2 (lp x).re (lp x).im)) dx :=
      (measurable_const.mul ((him.neg.mul (hm 1)).add (hre.mul (hm 2)))).aemeasurable
    have mb : AEMeasurable (fun x : Point => -c2 * ((((toC x)⁻¹.re : ℝ) : ℂ) * F 1 (lp x).re (lp x).im +
        (((toC x)⁻¹.im : ℝ) : ℂ) * F 2 (lp x).re (lp x).im)) dx :=
      (measurable_const.mul ((hre.mul (hm 1)).add (him.mul (hm 2)))).aemeasurable
    have hmeas : AEMeasurable (velFnFull F) dx := by
      refine (PiLp.continuous_toLp 2 (fun _ : Idx => ℂ)).measurable.comp_aemeasurable
        (aemeasurable_pi_lambda _ ?_)
      intro k
      fin_cases k
      · simpa using ma
      · simpa using mb
    refine memLp_supp L _ hmeas.aestronglyMeasurable (‖c2‖ * (C₁ + C₂) + ‖c2‖ * (C₁ + C₂))
      ?_ (fun x hx hr => ?_)
    · filter_upwards [hΩ] with x hx
      have hr' : ‖(((toC x)⁻¹.re : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (norm_inv_le hx)
      have hi' : ‖(((toC x)⁻¹.im : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans (norm_inv_le hx)
      have h1 := hC₁ _ (lp x).im (lp_facts hx).1
      have h2 := hC₂ _ (lp x).im (lp_facts hx).1
      refine (norm_euc2_le _).trans (add_le_add ?_ ?_)
      · simp only [velFnFull, PiLp.toLp_apply, Matrix.cons_val_zero]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (comp_le2 _ _ _ _ _ _ (by rw [norm_neg]; exact hi') hr' h1 h2) (norm_nonneg _)
      · simp only [velFnFull, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [norm_mul, norm_neg]
        exact mul_le_mul_of_nonneg_left (comp_le2 _ _ _ _ _ _ hr' hi' h1 h2) (norm_nonneg _)
    · have e1 := (h 1).far _ (lp x).im (lp_far_L hx hr)
      have e2 := (h 2).far _ (lp x).im (lp_far_L hx hr)
      ext k
      fin_cases k <;> simp [velFnFull, e1, e2]

/-! ## 4. The slots of `hqPk` -/

section Slots
variable {G : ℂ → ℂ} {K : ℝ≥0} {L : ℝ} (hG : LipschitzWith K G)
  (hfar : ∀ w : ℂ, L ≤ w.re → G w = 0)
include hG hfar

lemma bddFar_exp : BddFar L (fun ξ θ => ((Real.exp ξ : ℝ) : ℂ) * G (pt ξ θ)) := by
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  refine ⟨((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
      (hG.continuous.comp cont_ptU)).measurable,
    ⟨Real.exp L * (K * |L|), by positivity, fun ξ θ hξ => ?_⟩,
    fun ξ θ hξ => by rw [hfar _ (by rw [pt_re]; exact hξ.le), mul_zero]⟩
  by_cases hξL : ξ ≤ L
  · have h0 : G (pt L θ) = 0 := hfar _ (by rw [pt_re])
    have hd := hG.dist_le_mul (pt ξ θ) (pt L θ)
    rw [dist_eq_norm, dist_eq_norm, h0, sub_zero] at hd
    have hn : ‖pt ξ θ - pt L θ‖ = L - ξ := by
      rw [show pt ξ θ - pt L θ = ((ξ - L : ℝ) : ℂ) by simp only [pt]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    rw [hn] at hd
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos ξ)]
    have e1 : Real.exp ξ ≤ Real.exp L := Real.exp_le_exp.2 hξL
    have e2 : (K : ℝ) * (L - ξ) ≤ K * |L| :=
      mul_le_mul_of_nonneg_left (by rw [abs_of_pos (by linarith)]; linarith) hK
    exact mul_le_mul e1 (hd.trans e2) (norm_nonneg _) (Real.exp_pos L).le
  · rw [hfar _ (by rw [pt_re]; exact (not_le.1 hξL).le), mul_zero, norm_zero]
    positivity

lemma bddFar_dξ : BddFar L (auxDξ G) := by
  have hc : Continuous (fun p : ℝ × ℝ => G (pt p.2 p.1)) :=
    hG.continuous.comp (cont_ptU.comp continuous_swap)
  have hm := measurable_deriv_with_param (f := fun θ s => G (pt s θ)) hc
  refine ⟨hm.comp measurable_swap, ⟨((K * 1 : ℝ≥0) : ℝ), NNReal.coe_nonneg _, fun ξ θ _ =>
    norm_deriv_le_of_lipschitz (hG.comp (lip_ptξ θ))⟩, fun ξ θ hξ => ?_⟩
  have e : (fun s : ℝ => G (pt s θ)) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    exact hfar _ (by rw [pt_re]; exact (mem_Ioi.1 hs).le)
  simp only [auxDξ]
  rw [e.deriv_eq, deriv_const]

lemma bddFar_dθ : BddFar L (auxDθ G) := by
  have hc : Continuous (fun p : ℝ × ℝ => G (pt p.1 p.2)) := hG.continuous.comp cont_ptU
  have hm := measurable_deriv_with_param (f := fun ξ t => G (pt ξ t)) hc
  refine ⟨hm, ⟨((K * 1 : ℝ≥0) : ℝ), NNReal.coe_nonneg _, fun ξ θ _ =>
    norm_deriv_le_of_lipschitz (hG.comp (lip_ptθ ξ))⟩, fun ξ θ hξ => ?_⟩
  have e : (fun t : ℝ => G (pt ξ t)) = fun _ => (0 : ℂ) :=
    funext fun t => hfar _ (by rw [pt_re]; exact hξ.le)
  simp only [auxDθ]
  rw [e, deriv_const]

end Slots

lemma bddFar_hqPk (κ : ℝ) {H Q : ℂ → ℂ} {KH KQ : ℝ≥0} {L : ℝ} (hH : LipschitzWith KH H)
    (hHf : ∀ w : ℂ, L ≤ w.re → H w = 0) (hQ : LipschitzWith KQ Q)
    (hQf : ∀ w : ℂ, L ≤ w.re → Q w = 0) : ∀ s, BddFar L (hqPk κ H Q s) := by
  intro s
  fin_cases s
  · exact bddFar_exp hH hHf
  · exact ((bddFar_dξ hH hHf).sub (bddFar_dθ hQ hQf)).const_mul _
  · exact ((bddFar_dθ hH hHf).add (bddFar_dξ hQ hQf)).const_mul _

/-! ## 5. The L² hypotheses and the orthogonality -/

/-- **The L² hypothesis of `hq_orth_k`** (even parity). -/
theorem fl2_even (κ : ℝ) {cσ cτ : ℕ → ℕ → ℂ} (hσ : OuterBC M cσ) (hτ : OuterBC M cτ) :
    FL2 (hqPk κ (ext M cσ) (ext M cτ)) := by
  obtain ⟨KH, hH⟩ := ext_lipschitz M hσ
  obtain ⟨KQ, hQ⟩ := ext_lipschitz M hτ
  exact (fl2_iff_full _).2 (fl2Full_of (bddFar_evenExt (bddFar_hqPk κ hH
    (fun w hw => ext_far M hσ hw) hQ (fun w hw => ext_far M hτ hw))))

/-- **The L² hypothesis of `hq_orth_odd_k`** (odd parity). -/
theorem fl2_odd (κ : ℝ) {cσ cτ : ℕ → ℕ → ℂ} (hσ : OuterBC M cσ) (hτ : OuterBC M cτ) :
    FL2Full (flatOddExt (hqPk κ (ext M cσ) (ext M cτ))) := by
  obtain ⟨KH, hH⟩ := ext_lipschitz M hσ
  obtain ⟨KQ, hQ⟩ := ext_lipschitz M hτ
  exact fl2Full_of (bddFar_oddExt (bddFar_hqPk κ hH
    (fun w hw => ext_far M hσ hw) hQ (fun w hw => ext_far M hτ hw)))

/-- **Orthogonality of the separation stress field, parity 'e'** (τ = 0 on the axis), every κ > 0. -/
theorem sep_orth_even (κ : ℝ) [Fact (0 < κ)] {cσ cτ : ℕ → ℕ → ℂ} (hσ : OuterBC M cσ)
    (hτ : OuterBC M cτ) (hτa : AxisBC M cτ) (x : VK.Vκ κ) :
    inner ℂ (VK.em κ x) (flatFeature (hqPk κ (ext M cσ) (ext M cτ))) = 0 := by
  obtain ⟨KH, hH⟩ := ext_lipschitz M hσ
  obtain ⟨KQ, hQ⟩ := ext_lipschitz M hτ
  exact hq_orth_k κ hH hQ (ext_periodic M cσ) (ext_even M cσ) (ext_periodic M cτ) (ext_even M cτ)
    (fun w hw => ext_axis M hτa hw) (fl2_even M κ hσ hτ) x

/-- **Orthogonality of the separation stress field, parity 'o'** (σ = 0 on the axis), every κ > 0. -/
theorem sep_orth_odd (κ : ℝ) [Fact (0 < κ)] {cσ cτ : ℕ → ℕ → ℂ} (hσ : OuterBC M cσ)
    (hτ : OuterBC M cτ) (hσa : AxisBC M cσ) (x : VK.Vκ κ) :
    inner ℂ (VK.em κ x) (flatFeatureO (hqPk κ (ext M cσ) (ext M cτ))) = 0 := by
  obtain ⟨KH, hH⟩ := ext_lipschitz M hσ
  obtain ⟨KQ, hQ⟩ := ext_lipschitz M hτ
  exact hq_orth_odd_k κ hH hQ (ext_periodic M cσ) (ext_even M cσ) (fun w hw => ext_axis M hσa hw)
    (ext_periodic M cτ) (ext_even M cτ) (fl2_odd M κ hσ hτ) x

end SepStress
end Karman.Wake

#print axioms Karman.Wake.SepStress.ext_lipschitz
#print axioms Karman.Wake.SepStress.ext_far
#print axioms Karman.Wake.SepStress.ext_periodic
#print axioms Karman.Wake.SepStress.ext_even
#print axioms Karman.Wake.SepStress.ext_axis
#print axioms Karman.Wake.SepStress.ext_pt
#print axioms Karman.Wake.SepStress.fl2_even
#print axioms Karman.Wake.SepStress.fl2_odd
#print axioms Karman.Wake.SepStress.sep_orth_even
#print axioms Karman.Wake.SepStress.sep_orth_odd
