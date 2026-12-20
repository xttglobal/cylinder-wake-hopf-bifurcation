import Karman.StreamLinear
import Karman.StreamNorm
import Karman.MassMap
import Karman.CompFit

/-! # `hCompression` from the certified compression integral

`notes/lean/compressed-trials-spec.md`, "Helper finding: the certified compression integral". The verified
rerun bounds `‖V l j − C₀ l j‖` through `proof/modes.py:compression()` (fb00dd7), which calls the C kernel
`compression` of `proof/modes.cpp`. For the difference `d` (compressed minus jet trial, orders 0, 1, 3) that
kernel encloses from above, cell by cell of the trial mesh `[bx i, bx (i+1)] × [θk j, θk (j+1)]`
(`θ ∈ (0, π)` only), the integral of `e^{−2 bx i} |ΔΨ|² + .035 (|Ψ_ξ|² + |Ψ_θ|²)`, `Ψ = trialPsi d`.

* `leftKnot ξ` is the left knot of the radial cell containing `ξ` (`bx i` for `ξ ∈ [bx i, bx (i+1))`).
* `progNorm2 d` is that integral, over the rectangle `(0, ξL) × (0, π)` of `ℝ × ℝ`, with the derivatives of
  `StreamNorm` (`lapLP`, `dξ`, `dθ`).
* `norm_sq_le_progNorm2`: `‖toVκ (streamField (trialPsi d) …)‖² ≤ progNorm2 d`, from `inner_streamField_even`,
  `e^{−2ξ} ≤ e^{−2 leftKnot ξ}` and `κ = rotKappa 1 ≤ .035`.
* `hCompression_of_progNorm2`: the (b) premises `progNorm2 (compDiff A C l j) < (nano l j)²` give the clause
  `hCompression` of `cylinder_wake` (`Main.lean`), with `V = trialV A`, `C₀ = C0 C`. `nano l j` is already the
  real number `cap / 10⁹` (`CompFit.lean`).

Control: `not_rotKappa_le`: `rotKappa 1 ≤ .0349` is false (the shift comparison is not slack at four digits).
-/

noncomputable section
namespace Karman.Wake
namespace Compression
open MeasureTheory Set TrialData TrialStream
open scoped ComplexConjugate Real

open Classical in
/-- The index of the radial cell whose left knot is the largest knot `≤ ξ` (capped at `536`). -/
def cellIdx (ξ : ℝ) : ℕ := Nat.findGreatest (fun i => bx i ≤ ξ) 536

/-- The left knot of the radial cell containing `ξ`. -/
def leftKnot (ξ : ℝ) : ℝ := bx (cellIdx ξ)

theorem cellIdx_le (ξ : ℝ) : cellIdx ξ ≤ 536 := Nat.findGreatest_le _

theorem cellIdx_mono : Monotone cellIdx := fun _ _ hab =>
  Nat.findGreatest_mono_left (fun _ hi => le_trans hi hab) 536

theorem leftKnot_mono : Monotone leftKnot := fun _ b hab =>
  Hermite1D.t_mono bx_strict (cellIdx_mono hab) (cellIdx_le b)

theorem measurable_leftKnot : Measurable leftKnot := leftKnot_mono.measurable

theorem leftKnot_nonneg (ξ : ℝ) : 0 ≤ leftKnot ξ := by
  have := Hermite1D.t_mono bx_strict (Nat.zero_le (cellIdx ξ)) (cellIdx_le ξ)
  rwa [bx_zero] at this

theorem leftKnot_le {ξ : ℝ} (hξ : 0 ≤ ξ) : leftKnot ξ ≤ ξ := by
  classical
  have h : bx 0 ≤ ξ := by rw [bx_zero]; exact hξ
  exact Nat.findGreatest_spec (P := fun i => bx i ≤ ξ) (Nat.zero_le 536) h

/-- The density the compression kernel integrates, at `p = (ξ, θ)`:
`e^{−2 leftKnot ξ} |ΔΨ|² + .035 (|Ψ_ξ|² + |Ψ_θ|²)`. -/
def progDensity (Ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-2 * leftKnot p.1) * ‖lapLP Ψ (p.1 + p.2 * Complex.I)‖ ^ 2 +
    0.035 * (‖dξ Ψ (p.1 + p.2 * Complex.I)‖ ^ 2 + ‖dθ Ψ (p.1 + p.2 * Complex.I)‖ ^ 2)

/-- The certified compression integral of the stream vector `d`, over `0 < ξ < ξL`, `0 < θ < π`. -/
def progNorm2 (d : ℕ → ℂ) : ℝ :=
  ∫ p in Ioo 0 ξL ×ˢ Ioo 0 π, progDensity (trialPsi d) p

theorem trialPsi_even (d : ℕ → ℂ) (w : ℂ) : trialPsi d (conj w) = trialPsi d w := by
  simp only [trialPsi, Complex.conj_re, Complex.conj_im, TrialAngular.rho_neg]

theorem rotKappa_le : rotKappa 1 ≤ 0.035 := by norm_num [rotKappa]

/-- Control (must fail): the shift `.0349` would not dominate `κ = rotKappa 1`. -/
theorem not_rotKappa_le : ¬ rotKappa 1 ≤ 0.0349 := by norm_num [rotKappa]

lemma measurable_progDensity (Ψ : ℂ → ℂ) : Measurable (progDensity Ψ) := by
  have hξ : Measurable (dξ Ψ) := measurable_fderiv_apply_const ℝ Ψ 1
  have hθ : Measurable (dθ Ψ) := measurable_fderiv_apply_const ℝ Ψ Complex.I
  have he : Measurable fun p : ℝ × ℝ => Real.exp (-2 * leftKnot p.1) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_leftKnot.comp measurable_fst))
  unfold progDensity
  exact (he.mul (((measurable_lapLP Ψ).comp measurable_rectMap).norm.pow_const 2)).add
    (measurable_const.mul (((hξ.comp measurable_rectMap).norm.pow_const 2).add
      ((hθ.comp measurable_rectMap).norm.pow_const 2)))

lemma integrableOn_progDensity {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξ₀ : ℝ} (h : StreamHyp Ψ c₀ ξ₀) (s : Set (ℝ × ℝ))
    (hs : volume s < ⊤) : IntegrableOn (progDensity Ψ) s := by
  obtain ⟨L, hL⟩ := h.norm_lapLP_le
  obtain ⟨M, hM⟩ := h.bound
  have hd : ∀ u w : ℂ, ‖u‖ = 1 → ‖fderiv ℝ Ψ w u‖ ≤ M := fun u w hu =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hu, mul_one]; exact hM w)
  refine IntegrableOn.of_bound hs (measurable_progDensity Ψ).aestronglyMeasurable
    (1 * L ^ 2 + 0.035 * (M ^ 2 + M ^ 2)) (ae_of_all _ fun p => ?_)
  have h1 : Real.exp (-2 * leftKnot p.1) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [leftKnot_nonneg p.1])
  have hl := hL (p.1 + p.2 * Complex.I)
  have hx := hd 1 (p.1 + p.2 * Complex.I) (by simp)
  have ht := hd Complex.I (p.1 + p.2 * Complex.I) (by simp)
  have hl0 := norm_nonneg (lapLP Ψ (p.1 + p.2 * Complex.I))
  have hx0 := norm_nonneg (dξ Ψ (p.1 + p.2 * Complex.I))
  have ht0 := norm_nonneg (dθ Ψ (p.1 + p.2 * Complex.I))
  have hnn : 0 ≤ progDensity Ψ p := by unfold progDensity; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  unfold progDensity
  have a1 : ‖lapLP Ψ (p.1 + p.2 * Complex.I)‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have a2 : ‖dξ Ψ (p.1 + p.2 * Complex.I)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have a3 : ‖dθ Ψ (p.1 + p.2 * Complex.I)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ht0 ht 2
  gcongr

/-- The real part of the strip density of a stream with itself. -/
lemma stripDensity_self (κ : ℝ) (Ψ : ℂ → ℂ) (w : ℂ) :
    stripDensity κ Ψ Ψ w = ((Real.exp (-2 * w.re) * ‖lapLP Ψ w‖ ^ 2 +
      κ * (‖dξ Ψ w‖ ^ 2 + ‖dθ Ψ w‖ ^ 2) : ℝ) : ℂ) := by
  simp only [stripDensity, Complex.conj_mul']
  push_cast
  ring

/-- **The squared `V_κ` norm of a trial field is at most the certified compression integral.** -/
theorem norm_sq_le_progNorm2 (d : ℕ → ℂ) :
    ‖VK.toVκ (rotKappa 1) (streamField (trialPsi d) (d 0) ξL (trial_streamHyp d) (rotKappa 1))‖ ^ 2 ≤
      progNorm2 d := by
  set h := trial_streamHyp d
  set v := VK.toVκ (rotKappa 1) (streamField (trialPsi d) (d 0) ξL h (rotKappa 1))
  set S : ℝ × ℝ → ℂ := fun p => stripDensity (rotKappa 1) (trialPsi d) (trialPsi d) (p.1 + p.2 * Complex.I)
  have hsub : Ioo 0 ξL ×ˢ Ioo 0 π ⊆ Ioo 0 ξL ×ˢ Ioo (-π) π :=
    prod_mono le_rfl (Ioo_subset_Ioo_left (by linarith [Real.pi_pos]))
  have hint : IntegrableOn S (Ioo 0 ξL ×ˢ Ioo 0 π) :=
    (integrableOn_rect h h (rotKappa 1) ξL).mono_set hsub
  have hfin : volume (Ioo 0 ξL ×ˢ Ioo 0 π : Set (ℝ × ℝ)) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h1 : inner ℂ v v = ∫ p in Ioo 0 ξL ×ˢ Ioo 0 π, S p := by
    rw [inner_streamField_even h h (trialPsi_even d) (trialPsi_even d) (rotKappa 1)]
    have hint' := hint
    rw [Measure.volume_eq_prod] at hint' ⊢
    rw [setIntegral_prod _ hint']
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1, ← integral_re hint]
  refine setIntegral_mono_on hint.re (integrableOn_progDensity h _ hfin)
    (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
  have hre : ((p.1 : ℂ) + p.2 * Complex.I).re = p.1 := by simp
  simp only [S, stripDensity_self, RCLike.re_to_complex, Complex.ofReal_re, hre, progDensity]
  have hξ : 0 < p.1 := hp.1.1
  have e1 : Real.exp (-2 * p.1) ≤ Real.exp (-2 * leftKnot p.1) :=
    Real.exp_le_exp.2 (by linarith [leftKnot_le hξ.le])
  exact add_le_add (mul_le_mul_of_nonneg_right e1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right rotKappa_le (by positivity))

/-! ## The clause `hCompression` of `cylinder_wake` -/

/-- The kernel's difference for side `l`, order `j` (`j ∈ {0, 1, 3}`, archive order `0, 1, 2`): the compressed
stream vector minus the jet trial (`modes.cpp:compression`, `b = p − y`). -/
def compDiff (A : TrialArchive) (C : Compressed.CompressedArchive) (l j : ℕ) : ℕ → ℂ :=
  if h : l < 2 ∧ j < 6 ∧ (if j = 3 then 2 else j) < 3 then
    Compressed.xc (C.coeff ⟨l, h.1⟩ ⟨_, h.2.2⟩) - A.coeff ⟨l, h.1⟩ ⟨j, h.2.1⟩
  else 0

theorem C0_sub_trialV (A : TrialArchive) (C : Compressed.CompressedArchive) {l j : ℕ} (hl : l < 2)
    (hj : j = 0 ∨ j = 1 ∨ j = 3) :
    Compressed.C0 C l j - trialV A l j =
      VK.toVκ (rotKappa 1) (streamField (trialPsi (compDiff A C l j)) (compDiff A C l j 0) ξL
        (trial_streamHyp _) (rotKappa 1)) := by
  have hj6 : j < 6 := by omega
  have ho : (if j = 3 then 2 else j) < 3 := by split_ifs <;> omega
  have hc : compDiff A C l j =
      Compressed.xc (C.coeff ⟨l, hl⟩ ⟨_, ho⟩) - A.coeff ⟨l, hl⟩ ⟨j, hj6⟩ := by
    rw [compDiff, dif_pos ⟨hl, hj6, ho⟩]
  rw [hc, trialV_eq A hl hj6, Compressed.C0, Compressed.compressedV, dif_pos ⟨hl, ho⟩,
    toVκ_streamField_trial_sub]

theorem nano_pos (l j : ℕ) : 0 < nano l j := by
  unfold nano; split_ifs <;> norm_num

/-- **`hCompression` from the six certified comparisons.** -/
theorem hCompression_of_progNorm2 (A : TrialArchive) (C : Compressed.CompressedArchive)
    (hb : ∀ l ≤ 1, ∀ j ∈ [0,1,3], progNorm2 (compDiff A C l j) < nano l j ^ 2) :
    ∀ l ≤ 1, ∀ j ∈ [0,1,3], ‖trialV A l j - Compressed.C0 C l j‖ < nano l j := by
  intro l hl j hj
  have hj' : j = 0 ∨ j = 1 ∨ j = 3 := by simpa using hj
  rw [norm_sub_rev, C0_sub_trialV A C (by omega) hj']
  exact lt_of_pow_lt_pow_left₀ 2 (nano_pos l j).le
    (lt_of_le_of_lt (norm_sq_le_progNorm2 _) (hb l hl j hj))

end Compression
end Karman.Wake

#print axioms Karman.Wake.Compression.norm_sq_le_progNorm2
#print axioms Karman.Wake.Compression.hCompression_of_progNorm2
#print axioms Karman.Wake.Compression.not_rotKappa_le
