import Karman.StressColumns
import Karman.BaseLocProof

/-! # The stress columns are square integrable: `rT A k i` is the true feature

The representatives `curlFn (stressFlat A k i)` and `velFn (stressFlat A k i)` are in L²(Ω), so `rT A k i` is
the `toLp` of them and not the `else 0` branch of `flatFeature` (`stress_memLp`, `rT_eq`).

Route: a half-strip function is `Good` if it is a.e.-strongly measurable and a.e. bounded on the half strip
`stripS` = (0, ∞) × [0, π] (for `volume.restrict stripS`) and zero for `ξ > ξL`; a factor is `Loc` if it is
a.e.-strongly measurable there and a.e. bounded on its part `ξ ≤ ξL`. `Loc · Good` is `Good`. Every stress term
is a sum of constants times `Loc` factors (the program fields `f_m`) times one `Good` trial quantity (`lap`,
`ψ_ξ`, `ψ_θ` of a `StreamHyp` stream; `H`, `Q` and their coordinate derivatives, Lipschitz and zero for
`Re w ≥ ξL`). The fold x ↦ (Re log x, |Im log x|) is quasi-measure-preserving from dx to the half strip
(`qmp_fold`: a differentiable map sends null sets to null sets), so a `Good` triple gives representatives that
are a.e.-strongly measurable, a.e. bounded on Ω and zero outside the ball of radius `e^{ξL}`, hence in L².

`f₀ = e^{−ξ}`, `f₁ = e^{ξ}` and (from `BaseLocProof`) `f₂, f₃, f₅, f₆` are proved `Loc` (`loc_first`).
BLOCKED (explicit hypothesis `BaseLocOpen`): `f₄, f₉` (second derivatives of the base stream) and
`f₇, f₈, f₁₀, f₁₁` (λ-derivatives) are `Loc`; see `notes/lean/base-complex-done.md`, Rounds 3–4.
-/

noncomputable section
namespace Karman.Wake
namespace Stress
open MeasureTheory Set Filter
open scoped ComplexConjugate Real NNReal Topology

/-- The closed half strip `ξ > 0`, `θ ∈ [0, π]` of the flat variables. -/
def stripS : Set (ℝ × ℝ) := Ioi 0 ×ˢ Icc 0 π

lemma measurableSet_stripS : MeasurableSet stripS := measurableSet_Ioi.prod measurableSet_Icc

lemma ae_stripS {P : ℝ × ℝ → Prop} (h : ∀ p : ℝ × ℝ, 0 < p.1 → p.2 ∈ Icc 0 π → P p) :
    ∀ᵐ p ∂(volume.restrict stripS), P p :=
  (ae_restrict_iff' measurableSet_stripS).2 (ae_of_all _ fun p hp => h p hp.1 hp.2)

/-- A.e.-strongly measurable and a.e. bounded on the half strip, zero for `ξ > ξL`. -/
structure Good (g : ℝ → ℝ → ℂ) : Prop where
  meas : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 p.2) (volume.restrict stripS)
  bdd : ∃ C, ∀ᵐ p ∂(volume.restrict stripS), ‖g p.1 p.2‖ ≤ C
  far : ∀ ξ θ, TrialStream.ξL < ξ → g ξ θ = 0

/-- A.e.-strongly measurable on the half strip and a.e. bounded on its part `ξ ≤ ξL`. -/
structure Loc (g : ℝ → ℝ → ℂ) : Prop where
  meas : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 p.2) (volume.restrict stripS)
  bdd : ∃ C, ∀ᵐ p ∂(volume.restrict stripS), p.1 ≤ TrialStream.ξL → ‖g p.1 p.2‖ ≤ C

/-- `Good` from a measurable function with a pointwise bound on the half strip. -/
lemma Good.of_pt {g : ℝ → ℝ → ℂ} (hm : Measurable (fun p : ℝ × ℝ => g p.1 p.2)) (C : ℝ)
    (hb : ∀ ξ θ, 0 < ξ → θ ∈ Icc 0 π → ‖g ξ θ‖ ≤ C) (hf : ∀ ξ θ, TrialStream.ξL < ξ → g ξ θ = 0) :
    Good g :=
  ⟨hm.aestronglyMeasurable, ⟨C, ae_stripS fun p h1 h2 => hb p.1 p.2 h1 h2⟩, hf⟩

/-- `Loc` from a measurable function with a pointwise bound on `0 < ξ ≤ ξL`, `θ ∈ [0, π]`. -/
lemma Loc.of_pt {g : ℝ → ℝ → ℂ} (hm : Measurable (fun p : ℝ × ℝ => g p.1 p.2)) (C : ℝ)
    (hb : ∀ ξ θ, 0 < ξ → ξ ≤ TrialStream.ξL → θ ∈ Icc 0 π → ‖g ξ θ‖ ≤ C) : Loc g :=
  ⟨hm.aestronglyMeasurable, ⟨C, ae_stripS fun p h1 h2 h3 => hb p.1 p.2 h1 h3 h2⟩⟩

/-! ## Closure -/

lemma Good.zero : Good (fun _ _ => 0) :=
  ⟨aestronglyMeasurable_const, ⟨0, ae_of_all _ fun _ => by simp⟩, fun _ _ _ => rfl⟩

lemma Good.add {f g : ℝ → ℝ → ℂ} (hf : Good f) (hg : Good g) : Good (fun ξ θ => f ξ θ + g ξ θ) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, ⟨C + D, by
    filter_upwards [hC, hD] with p h1 h2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)⟩,
    fun ξ θ h => by simp [hf.far ξ θ h, hg.far ξ θ h]⟩

lemma Good.sub {f g : ℝ → ℝ → ℂ} (hf : Good f) (hg : Good g) : Good (fun ξ θ => f ξ θ - g ξ θ) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  exact ⟨hf.meas.sub hg.meas, ⟨C + D, by
    filter_upwards [hC, hD] with p h1 h2
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)⟩,
    fun ξ θ h => by simp [hf.far ξ θ h, hg.far ξ θ h]⟩

lemma Good.neg {f : ℝ → ℝ → ℂ} (hf : Good f) : Good (fun ξ θ => -f ξ θ) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.meas.neg, ⟨C, by filter_upwards [hC] with p h1; rw [norm_neg]; exact h1⟩,
    fun ξ θ h => by simp [hf.far ξ θ h]⟩

lemma Good.const_mul (c : ℂ) {f : ℝ → ℝ → ℂ} (hf : Good f) : Good (fun ξ θ => c * f ξ θ) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨aestronglyMeasurable_const.mul hf.meas, ⟨‖c‖ * C, by
    filter_upwards [hC] with p h1
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)⟩,
    fun ξ θ h => by simp [hf.far ξ θ h]⟩

lemma Good.mul {f g : ℝ → ℝ → ℂ} (hf : Loc f) (hg : Good g) : Good (fun ξ θ => f ξ θ * g ξ θ) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, ⟨max C 0 * max D 0, ?_⟩,
    fun ξ θ h => by simp [hg.far ξ θ h]⟩
  filter_upwards [hC, hD] with p h1 h2
  by_cases hξ : p.1 ≤ TrialStream.ξL
  · rw [norm_mul]
    exact mul_le_mul (le_max_of_le_left (h1 hξ)) (le_max_of_le_left h2)
      (norm_nonneg _) (le_max_right _ _)
  · rw [hg.far p.1 p.2 (not_le.1 hξ), mul_zero, norm_zero]
    exact mul_nonneg (le_max_right _ _) (le_max_right _ _)

lemma Good.ite (p : Prop) [Decidable p] {g : ℝ → ℝ → ℂ} (hg : Good g) :
    Good (fun ξ θ => if p then g ξ θ else 0) := by
  by_cases hp : p
  · simpa only [hp, if_true] using hg
  · simpa only [hp, if_false] using Good.zero

lemma Good.sum {ι : Type*} (s : Finset ι) (G : ι → ℝ → ℝ → ℂ) (h : ∀ i ∈ s, Good (G i)) :
    Good (fun ξ θ => ∑ i ∈ s, G i ξ θ) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact Good.zero
  · intro a s ha ih h
    have e : (fun ξ θ => ∑ i ∈ insert a s, G i ξ θ) = fun ξ θ => G a ξ θ + ∑ i ∈ s, G i ξ θ := by
      funext ξ θ
      exact Finset.sum_insert ha
    rw [e]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Loc.const_mul (c : ℂ) {f : ℝ → ℝ → ℂ} (hf : Loc f) : Loc (fun ξ θ => c * f ξ θ) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨aestronglyMeasurable_const.mul hf.meas, ⟨‖c‖ * C, by
    filter_upwards [hC] with p h1 h2
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h1 h2) (norm_nonneg _)⟩⟩

lemma Loc.neg {f : ℝ → ℝ → ℂ} (hf : Loc f) : Loc (fun ξ θ => -f ξ θ) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.meas.neg, ⟨C, by filter_upwards [hC] with p h1 h2; rw [norm_neg]; exact h1 h2⟩⟩

/-! ## The trial quantities -/

lemma measurable_ptU : Measurable (fun p : ℝ × ℝ => pt p.1 p.2) :=
  ((Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable

@[simp] lemma pt_re (ξ θ : ℝ) : (pt ξ θ).re = ξ := by simp [pt]

section Stream
variable {Ψ : ℂ → ℂ} {c₀ : ℂ} (h : StreamHyp Ψ c₀ TrialStream.ξL)
include h

lemma good_lap : Good (fun ξ θ => lapLP Ψ (pt ξ θ)) := by
  obtain ⟨C, hC⟩ := h.norm_lapLP_le
  exact Good.of_pt ((measurable_lapLP Ψ).comp measurable_ptU) C (fun ξ θ _ _ => hC _) (fun ξ θ hξ => by
    simp [lapLP, h.fderiv2_far (show TrialStream.ξL ≤ (pt ξ θ).re by rw [pt_re]; exact hξ.le)])

lemma good_dξ : Good (fun ξ θ => dξ Ψ (pt ξ θ)) := by
  obtain ⟨M, hM⟩ := h.bound
  refine Good.of_pt ((measurable_fderiv_apply_const ℝ Ψ 1).comp measurable_ptU) M (fun ξ θ _ _ => ?_)
    (fun ξ θ hξ => by
      simp [dξ, h.fderiv_far (show TrialStream.ξL ≤ (pt ξ θ).re by rw [pt_re]; exact hξ.le)])
  calc ‖dξ Ψ (pt ξ θ)‖ ≤ ‖fderiv ℝ Ψ (pt ξ θ)‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M := by rw [norm_one, mul_one]; exact hM _

lemma good_dθ : Good (fun ξ θ => dθ Ψ (pt ξ θ)) := by
  obtain ⟨M, hM⟩ := h.bound
  refine Good.of_pt ((measurable_fderiv_apply_const ℝ Ψ Complex.I).comp measurable_ptU) M
    (fun ξ θ _ _ => ?_) (fun ξ θ hξ => by
      simp [dθ, h.fderiv_far (show TrialStream.ξL ≤ (pt ξ θ).re by rw [pt_re]; exact hξ.le)])
  calc ‖dθ Ψ (pt ξ θ)‖ ≤ ‖fderiv ℝ Ψ (pt ξ θ)‖ * ‖Complex.I‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M := by rw [Complex.norm_I, mul_one]; exact hM _

end Stream

section Aux
variable {G : ℂ → ℂ} {K : ℝ≥0} (hL : LipschitzWith K G)
  (hfar : ∀ w : ℂ, TrialStream.ξL ≤ w.re → G w = 0)
include hL hfar

omit hL hfar in
lemma lip_ptξ (θ : ℝ) : LipschitzWith 1 (fun s : ℝ => pt s θ) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm, show pt a θ - pt b θ = ((a - b : ℝ) : ℂ) by
    simp only [pt]; push_cast; ring, Complex.norm_real]
  simp

omit hL hfar in
lemma lip_ptθ (ξ : ℝ) : LipschitzWith 1 (fun t : ℝ => pt ξ t) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm, show pt ξ a - pt ξ b = ((a - b : ℝ) : ℂ) * Complex.I by
    simp only [pt]; push_cast; ring, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  simp

omit hL hfar in
lemma cont_ptU : Continuous (fun p : ℝ × ℝ => pt p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

lemma good_aux : Good (fun ξ θ => G (pt ξ θ)) := by
  refine Good.of_pt (hL.continuous.measurable.comp measurable_ptU) (K * TrialStream.ξL)
    (fun ξ θ h1 _ => ?_) (fun ξ θ hξ => hfar _ (by rw [pt_re]; exact hξ.le))
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  by_cases hξ : ξ ≤ TrialStream.ξL
  · have h0 : G (pt TrialStream.ξL θ) = 0 := hfar _ (by rw [pt_re])
    have hd := hL.dist_le_mul (pt ξ θ) (pt TrialStream.ξL θ)
    rw [dist_eq_norm, dist_eq_norm, h0, sub_zero] at hd
    have hn : ‖pt ξ θ - pt TrialStream.ξL θ‖ = TrialStream.ξL - ξ := by
      rw [show pt ξ θ - pt TrialStream.ξL θ = ((ξ - TrialStream.ξL : ℝ) : ℂ) by
        simp only [pt]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      ring
    rw [hn] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  · rw [hfar _ (by rw [pt_re]; exact (not_le.1 hξ).le), norm_zero]
    exact mul_nonneg hK AuxFields.ξL_nonneg

lemma good_auxDξ : Good (auxDξ G) := by
  have hc : Continuous (fun p : ℝ × ℝ => G (pt p.2 p.1)) :=
    hL.continuous.comp (cont_ptU.comp continuous_swap)
  have hm := measurable_deriv_with_param (f := fun θ s => G (pt s θ)) hc
  refine Good.of_pt (hm.comp measurable_swap) ((K * 1 : ℝ≥0) : ℝ) (fun ξ θ _ _ =>
    norm_deriv_le_of_lipschitz (hL.comp (lip_ptξ θ))) (fun ξ θ hξ => ?_)
  have e : (fun s : ℝ => G (pt s θ)) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    exact hfar _ (by rw [pt_re]; exact (mem_Ioi.1 hs).le)
  simp only [auxDξ]
  rw [e.deriv_eq, deriv_const]

lemma good_auxDθ : Good (auxDθ G) := by
  have hc : Continuous (fun p : ℝ × ℝ => G (pt p.1 p.2)) := hL.continuous.comp cont_ptU
  have hm := measurable_deriv_with_param (f := fun ξ t => G (pt ξ t)) hc
  refine Good.of_pt hm ((K * 1 : ℝ≥0) : ℝ) (fun ξ θ _ _ =>
    norm_deriv_le_of_lipschitz (hL.comp (lip_ptθ ξ))) (fun ξ θ hξ => ?_)
  have e : (fun t : ℝ => G (pt ξ t)) = fun _ => (0 : ℂ) :=
    funext fun t => hfar _ (by rw [pt_re]; exact hξ.le)
  simp only [auxDθ]
  rw [e, deriv_const]

end Aux

variable (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6)

lemma good_trialLap : Good (trialLap A k n) := good_lap (trial_streamHyp _)
lemma good_trialDx : Good (trialDx A k n) := good_dξ (trial_streamHyp _)
lemma good_trialDt : Good (trialDt A k n) := good_dθ (trial_streamHyp _)

lemma lipH : ∃ K, LipschitzWith K (archiveH A k n) := auxH_lipschitz _
lemma lipQ : ∃ K, LipschitzWith K (archiveQ A k n) := auxQ_lipschitz _

lemma good_H : Good (fun ξ θ => archiveH A k n (pt ξ θ)) :=
  good_aux (lipH A k n).choose_spec fun _ hw => auxH_far _ hw
lemma good_Q : Good (fun ξ θ => archiveQ A k n (pt ξ θ)) :=
  good_aux (lipQ A k n).choose_spec fun _ hw => auxQ_far _ hw
lemma good_HDξ : Good (auxDξ (archiveH A k n)) :=
  good_auxDξ (lipH A k n).choose_spec fun _ hw => auxH_far _ hw
lemma good_HDθ : Good (auxDθ (archiveH A k n)) :=
  good_auxDθ (lipH A k n).choose_spec fun _ hw => auxH_far _ hw
lemma good_QDξ : Good (auxDξ (archiveQ A k n)) :=
  good_auxDξ (lipQ A k n).choose_spec fun _ hw => auxQ_far _ hw
lemma good_QDθ : Good (auxDθ (archiveQ A k n)) :=
  good_auxDθ (lipQ A k n).choose_spec fun _ hw => auxQ_far _ hw

/-! ## The program fields -/

/-- BLOCKED hypothesis: the base fields `f₂..f₁₁` (true versions, `progField`) are jointly measurable and
bounded on `0 < ξ ≤ ξL`, `θ ∈ [0, π]`. -/
def BaseLoc : Prop := ∀ m, 2 ≤ m → m < 12 → Loc (progField m)

lemma loc_f0 : Loc (progField 0) := by
  have e : progField 0 = fun ξ _ => ((Real.exp (-ξ) : ℝ) : ℂ) := by
    funext ξ θ; simp [progField]
  rw [e]
  refine Loc.of_pt (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    continuous_fst.neg)).measurable 1 (fun ξ θ h1 _ _ => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by linarith)

lemma loc_f1 : Loc (progField 1) := by
  have e : progField 1 = fun ξ _ => ((Real.exp ξ : ℝ) : ℂ) := by
    funext ξ θ; simp [progField]
  rw [e]
  refine Loc.of_pt (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    continuous_fst)).measurable (Real.exp TrialStream.ξL) (fun ξ θ _ h2 _ => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 h2

/-- The closed half strip differs from the open strip of `BaseBound` by the two null lines θ = 0, π. -/
lemma restrict_stripS : volume.restrict stripS = volume.restrict BaseBound.strip := by
  refine Measure.restrict_congr_set ?_
  filter_upwards [ae_off_seams ∅ {0, π}] with p hp
  have h2 : p.2 ≠ 0 ∧ p.2 ≠ π := by simpa using hp.2
  apply propext
  constructor
  · rintro ⟨h1, h3, h4⟩
    exact ⟨h1, lt_of_le_of_ne h3 (Ne.symm h2.1), lt_of_le_of_ne h4 h2.2⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨h1, h3.le, h4.le⟩

/-- **The first-derivative base fields f₂, f₃, f₅, f₆ are `Loc`** (`BaseLocProof`). -/
theorem loc_first (m : ℕ) (hm : m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 6) : Loc (progField m) := by
  obtain ⟨C, hC⟩ := progField_first_ae m hm
  refine ⟨?_, ⟨C, ?_⟩⟩
  · rw [restrict_stripS]; exact (aemeasurable_progField_first m hm).aestronglyMeasurable
  · rw [restrict_stripS, ae_restrict_iff' BaseBound.isOpen_strip.measurableSet]
    filter_upwards [hC] with p hp hps _
    exact hp hps

/-- BLOCKED hypothesis: the base fields with second derivatives or λ-derivatives are `Loc`. -/
def BaseLocOpen : Prop := ∀ m ∈ ({4, 7, 8, 9, 10, 11} : Finset ℕ), Loc (progField m)

theorem baseLoc_of_open (hb : BaseLocOpen) : BaseLoc := by
  intro m h2 h12
  by_cases h : m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 6
  · exact loc_first m h
  · exact hb m (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

lemma loc_field (hb : BaseLoc) (m : ℕ) (hm : m < 12) : Loc (progField m) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m
    · exact loc_f0
    · exact loc_f1
  · exact hb m h hm

/-! ## From a `Good` triple to L² -/

lemma memLp_of_supp {E : Type*} [NormedAddCommGroup E] (f : Point → E)
    (hf : AEStronglyMeasurable f dx) (C : ℝ) (hb : ∀ᵐ x ∂dx, ‖f x‖ ≤ C)
    (hs : ∀ x ∈ Ω, Real.exp TrialStream.ξL < radius x → f x = 0) : MemLp f 2 dx := by
  set S := Metric.closedBall (0 : Point) (Real.exp TrialStream.ξL)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hfS : f =ᵐ[dx] S.indicator f := by
    filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet] with x hx
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
    · have h' : Real.exp TrialStream.ξL < ‖x‖ := by
        simpa [S, Metric.mem_closedBall, dist_zero_right] using h
      rw [hs x hx (h'.trans_le (norm_le_radius x))]
      simp [Set.indicator, h]
  refine (memLp_congr_ae hfS).2 ((memLp_indicator_iff_restrict hS).2 ?_)
  haveI : IsFiniteMeasure (dx.restrict S) := isFiniteMeasure_restrict.2
    (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le Ω S) measure_closedBall_lt_top))
  exact MemLp.of_bound hf.restrict C (ae_restrict_of_ae hb)

lemma measurable_lp : Measurable lp := Complex.measurable_log.comp toC.continuous.measurable

/-- On Ω: `ξ = Re lp x > 0`, `|Im lp x| ∈ [0, π]`, `‖toC x‖ ≥ 1`. -/
lemma lp_facts {x : Point} (hx : x ∈ Ω) :
    0 < (lp x).re ∧ |(lp x).im| ∈ Icc 0 π ∧ 1 ≤ ‖toC x‖ := by
  have hr : 1 < radius x := hx
  refine ⟨?_, ⟨abs_nonneg _, ?_⟩, ?_⟩
  · rw [lp, Complex.log_re, norm_toC]; exact Real.log_pos hr
  · rw [lp, Complex.log_im]; exact Complex.abs_arg_le_pi _
  · rw [norm_toC]; exact hr.le

lemma lp_far {x : Point} (hx : x ∈ Ω) (h : Real.exp TrialStream.ξL < radius x) :
    TrialStream.ξL < (lp x).re := by
  have hr : 1 < radius x := hx
  rw [lp, Complex.log_re, norm_toC]
  exact (Real.lt_log_iff_exp_lt (by linarith)).2 h

/-- The flat point of `x` folded to the upper half strip: `(Re lp x, |Im lp x|)`. -/
def fold (x : Point) : ℝ × ℝ := ((lp x).re, |(lp x).im|)

lemma measurable_fold : Measurable fold :=
  (Complex.measurable_re.comp measurable_lp).prodMk
    (continuous_abs.measurable.comp (Complex.measurable_im.comp measurable_lp))

/-- `(ξ, θ) ↦ e^{ξ + iθ}` as a point of the plane. -/
def unfold (p : ℝ × ℝ) : Point := toC.symm (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))

lemma differentiable_unfold : Differentiable ℝ unfold := by
  unfold unfold
  fun_prop

/-- **Null sets of the half strip pull back to dx-null sets** (`fold` is quasi-measure-preserving): a point of
Ω whose fold lies in N is e^{w} with w or w̄ in N ∩ stripS, and the differentiable map `unfold` sends null sets
to null sets. -/
lemma qmp_fold : Measure.QuasiMeasurePreserving fold dx (volume.restrict stripS) := by
  refine ⟨measurable_fold, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply measurable_fold hN]
  rw [Measure.restrict_apply hN] at h0
  set M := N ∩ stripS
  set σ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
  have hσ : Differentiable ℝ σ := by fun_prop
  have hσM : volume (σ '' M) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ hσ.differentiableOn h0
  have hMM : volume (M ∪ σ '' M) = 0 := measure_union_null h0 hσM
  have himg : volume (unfold '' (M ∪ σ '' M)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      differentiable_unfold.differentiableOn hMM
  have hsub : fold ⁻¹' N ∩ Ω ⊆ unfold '' (M ∪ σ '' M) := by
    rintro x ⟨hxN, hx⟩
    obtain ⟨h1, h2, h3⟩ := lp_facts hx
    have hz : toC x ≠ 0 := by
      intro h; rw [h, norm_zero] at h3; linarith
    have hun : unfold ((lp x).re, (lp x).im) = x := by
      simp only [unfold, Complex.re_add_im, lp, Complex.exp_log hz, ContinuousLinearEquiv.symm_apply_apply]
    have hfM : fold x ∈ M := ⟨hxN, h1, h2⟩
    refine ⟨((lp x).re, (lp x).im), ?_, hun⟩
    rcases le_or_gt 0 (lp x).im with him | him
    · left
      have : ((lp x).re, (lp x).im) = fold x := by simp [fold, abs_of_nonneg him]
      rw [this]; exact hfM
    · right
      refine ⟨fold x, hfM, ?_⟩
      simp [σ, fold, abs_of_neg him]
  change (volume.restrict Ω) (fold ⁻¹' N) = 0
  rw [Measure.restrict_apply (measurable_fold hN)]
  exact measure_mono_null hsub himg

lemma aesm_atHalf {g : ℝ → ℝ → ℂ}
    (hg : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 p.2) (volume.restrict stripS)) :
    AEStronglyMeasurable (fun x => atHalf g (lp x)) dx :=
  hg.comp_quasiMeasurePreserving qmp_fold

lemma bound_of_good {g : ℝ → ℝ → ℂ} (hg : Good g) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ x ∂dx, ‖atHalf g (lp x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hg.bdd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [qmp_fold.ae hC] with x hx
  exact le_max_of_le_left hx

lemma far_of_good {g : ℝ → ℝ → ℂ} (hg : Good g) {x : Point} (hx : x ∈ Ω)
    (h : Real.exp TrialStream.ξL < radius x) : atHalf g (lp x) = 0 :=
  hg.far _ _ (lp_far hx h)

lemma norm_inv_le {x : Point} (hx : x ∈ Ω) : ‖(toC x)⁻¹‖ ≤ 1 := by
  rw [norm_inv]; exact inv_le_one_of_one_le₀ (lp_facts hx).2.2

lemma memLp_curl (F : Flat) (h0 : Good (F 0)) : MemLp (curlFn F) 2 dx := by
  obtain ⟨C, hC0, hC⟩ := bound_of_good h0
  have hm : AEStronglyMeasurable (curlFn F) dx :=
    (measurable_const.mul (Complex.measurable_ofReal.comp
      (toC.continuous.norm.measurable.inv))).aestronglyMeasurable.mul (aesm_atHalf h0.meas)
  refine memLp_of_supp _ hm (‖c2‖ * C) ?_ (fun x hx h => ?_)
  · filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet, hC] with x hx hCx
    have hr : ‖((‖toC x‖⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, norm_inv, norm_norm, ← norm_inv]; exact norm_inv_le hx
    simp only [curlFn, norm_mul, norm_neg]
    calc ‖c2‖ * ‖((‖toC x‖⁻¹ : ℝ) : ℂ)‖ * ‖atHalf (F 0) (lp x)‖ ≤ ‖c2‖ * 1 * C := by
          gcongr
      _ = ‖c2‖ * C := by ring
  · simp [curlFn, far_of_good h0 hx h]

lemma norm_sgnIm_le (w : ℂ) : ‖sgnIm w‖ ≤ 1 := by
  unfold sgnIm; split_ifs <;> simp

lemma norm_euc2_le (v : EuclideanSpace ℂ Idx) : ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  calc √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ √((‖v 0‖ + ‖v 1‖) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (v 0), norm_nonneg (v 1)])
    _ = ‖v 0‖ + ‖v 1‖ := Real.sqrt_sq (by positivity)

lemma comp_le (P Q σ a b : ℂ) (C₁ C₂ : ℝ) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (hσ : ‖σ‖ ≤ 1)
    (ha : ‖a‖ ≤ C₁) (hb : ‖b‖ ≤ C₂) (_h1 : 0 ≤ C₁) (_h2 : 0 ≤ C₂) :
    ‖P * a + Q * (σ * b)‖ ≤ C₁ + C₂ := by
  calc ‖P * a + Q * (σ * b)‖ ≤ ‖P‖ * ‖a‖ + ‖Q‖ * (‖σ‖ * ‖b‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul]
    _ ≤ 1 * C₁ + 1 * (1 * C₂) := by gcongr
    _ = C₁ + C₂ := by ring

lemma memLp_vel (F : Flat) (h1 : Good (F 1)) (h2 : Good (F 2)) : MemLp (velFn F) 2 dx := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := bound_of_good h1
  obtain ⟨C₂, hC₂0, hC₂⟩ := bound_of_good h2
  have hre : Measurable (fun x : Point => (((toC x)⁻¹.re : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Complex.measurable_re.comp (toC.continuous.measurable.inv))
  have him : Measurable (fun x : Point => (((toC x)⁻¹.im : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Complex.measurable_im.comp (toC.continuous.measurable.inv))
  have hsg : Measurable (fun x : Point => sgnIm (lp x)) :=
    Measurable.ite (measurableSet_lt (Complex.measurable_im.comp measurable_lp) measurable_const)
      measurable_const measurable_const
  have ha := (aesm_atHalf h1.meas).aemeasurable
  have hb := (aesm_atHalf h2.meas).aemeasurable
  have ma : AEMeasurable (fun x : Point => c2 * (-(((toC x)⁻¹.im : ℝ) : ℂ) * atHalf (F 1) (lp x) +
      (((toC x)⁻¹.re : ℝ) : ℂ) * (sgnIm (lp x) * atHalf (F 2) (lp x)))) dx :=
    measurable_const.aemeasurable.mul ((him.aemeasurable.neg.mul ha).add
      (hre.aemeasurable.mul (hsg.aemeasurable.mul hb)))
  have mb : AEMeasurable (fun x : Point => -c2 * ((((toC x)⁻¹.re : ℝ) : ℂ) * atHalf (F 1) (lp x) +
      (((toC x)⁻¹.im : ℝ) : ℂ) * (sgnIm (lp x) * atHalf (F 2) (lp x)))) dx :=
    measurable_const.aemeasurable.mul ((hre.aemeasurable.mul ha).add
      (him.aemeasurable.mul (hsg.aemeasurable.mul hb)))
  have hm : AEMeasurable (velFn F) dx := by
    refine (PiLp.continuous_toLp 2 (fun _ : Idx => ℂ)).measurable.comp_aemeasurable
      (aemeasurable_pi_lambda _ ?_)
    intro k
    fin_cases k
    · simpa using ma
    · simpa using mb
  have hu : ∀ x ∈ Ω, ‖(((toC x)⁻¹.re : ℝ) : ℂ)‖ ≤ 1 ∧ ‖(((toC x)⁻¹.im : ℝ) : ℂ)‖ ≤ 1 := fun x hx => by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨(Complex.abs_re_le_norm _).trans (norm_inv_le hx),
      (Complex.abs_im_le_norm _).trans (norm_inv_le hx)⟩
  refine memLp_of_supp _ hm.aestronglyMeasurable (‖c2‖ * (C₁ + C₂) + ‖c2‖ * (C₁ + C₂))
    ?_ (fun x hx h => ?_)
  · filter_upwards [ae_restrict_mem VK.isOpen_Ω.measurableSet, hC₁, hC₂] with x hx hx1 hx2
    obtain ⟨hr, hi⟩ := hu x hx
    refine (norm_euc2_le _).trans (add_le_add ?_ ?_)
    · simp only [velFn, PiLp.toLp_apply, Matrix.cons_val_zero]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (comp_le _ _ _ _ _ _ _ (by rw [norm_neg]; exact hi) hr
        (norm_sgnIm_le _) hx1 hx2 hC₁0 hC₂0) (norm_nonneg _)
    · simp only [velFn, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (comp_le _ _ _ _ _ _ _ hr hi
        (norm_sgnIm_le _) hx1 hx2 hC₁0 hC₂0) (norm_nonneg _)
  · ext k
    fin_cases k <;> simp [velFn, far_of_good h1 hx h, far_of_good h2 hx h]

/-! ## The stress triples -/

/-- `convTerm` with the program fields abstracted (`P` in place of `progField`). -/
def convOf (P : ℕ → ℝ → ℝ → ℂ) (adj : Bool) (o : ℕ) (slot : Fin 3) (lap dx dt : ℂ) (ξ θ : ℝ) : ℂ :=
  let f := fun m => P (5 * o + m) ξ θ
  if adj then
    ![(LC : ℂ) * (f 6 * dx - f 5 * dt), -cc * f 4 * dt, cc * f 4 * dx] slot
  else
    ![0, cc * (f 3 * lap + f 4 * dt), -cc * (f 2 * lap + f 4 * dx)] slot

/-- `stressTerm` with every field abstracted, so that the closure steps never unfold the stored data. -/
def termOf (P : ℕ → ℝ → ℝ → ℂ) (adj : Bool) (L Dx Dt : ℝ → ℝ → ℂ) (H Q : ℂ → ℂ) (s : Fin 4)
    (slot : Fin 3) (ξ θ : ℝ) : ℂ :=
  let lap := L ξ θ
  let dx := Dx ξ θ
  let dt := Dt ξ θ
  let f := fun m => P m ξ θ
  match s with
  | 0 => ![f 0 * lap + f 1 * H (pt ξ θ),
          sk⁻¹ * (auxDξ H ξ θ - auxDθ Q ξ θ + nuS adj * dx),
          sk⁻¹ * (auxDθ H ξ θ + auxDξ Q ξ θ + nuS adj * dt)] slot +
        convOf P adj 0 slot lap dx dt ξ θ
  | 1 => ![eta * f 0 * lap, H0 * slopeS adj / sk * dx, H0 * slopeS adj / sk * dt] slot +
        convOf P adj 1 slot lap dx dt ξ θ
  | 2 => ![0, T0 / sk * dx, T0 / sk * dt] slot
  | 3 => ![eta ^ 2 * f 0 * lap, 0, 0] slot

lemma stressTerm_eq (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) (s : Fin 4) (slot : Fin 3) :
    (fun ξ θ => stressTerm A k n s slot ξ θ) = fun ξ θ => termOf progField (decide (k = 1))
      (trialLap A k n) (trialDx A k n) (trialDt A k n) (archiveH A k n) (archiveQ A k n) s slot ξ θ := by
  fin_cases s <;> rfl

lemma good_termOf {P : ℕ → ℝ → ℝ → ℂ} (hP : ∀ m < 12, Loc (P m)) (adj : Bool)
    {L Dx Dt : ℝ → ℝ → ℂ} {H Q : ℂ → ℂ} (hL : Good L) (hDx : Good Dx) (hDt : Good Dt)
    (hH : Good (fun ξ θ => H (pt ξ θ))) (hHξ : Good (auxDξ H)) (hHθ : Good (auxDθ H))
    (hQξ : Good (auxDξ Q)) (hQθ : Good (auxDθ Q)) (s : Fin 4) (slot : Fin 3) :
    Good (fun ξ θ => termOf P adj L Dx Dt H Q s slot ξ θ) := by
  cases adj <;> fin_cases s <;> fin_cases slot <;> simp [termOf, convOf] <;>
    repeat' (first
      | exact Good.zero | exact hL | exact hDx | exact hDt | exact hH
      | exact hHξ | exact hHθ | exact hQξ | exact hQθ
      | (apply hP) <;> norm_num
      | apply Loc.const_mul | apply Loc.neg
      | apply Good.add | apply Good.sub | apply Good.neg | apply Good.const_mul | apply Good.mul)

lemma good_stressTerm (hb : BaseLoc) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) (s : Fin 4)
    (slot : Fin 3) : Good (fun ξ θ => stressTerm A k n s slot ξ θ) := by
  rw [stressTerm_eq]
  exact good_termOf (fun m hm => loc_field hb m hm) _ (good_trialLap A k n) (good_trialDx A k n)
    (good_trialDt A k n) (good_H A k n) (good_HDξ A k n) (good_HDθ A k n) (good_QDξ A k n)
    (good_QDθ A k n) s slot

lemma good_stressFlat (hb : BaseLoc) (A : TrialData.TrialArchive) (k : Fin 2) (i : ℕ) (slot : Fin 3) :
    Good (stressFlat A k i slot) := by
  by_cases hi : i < 13
  · have e : stressFlat A k i slot = fun ξ θ => ∑ n : Fin 6, ∑ s : Fin 4,
        if JetData.degree n + shiftDeg s = JetData.degree i then stressTerm A k n s slot ξ θ else 0 := by
      funext ξ θ
      simp only [stressFlat, if_pos hi]
    rw [e]
    exact Good.sum _ _ fun n _ => Good.sum _ _ fun s _ => Good.ite _ (good_stressTerm hb A k n s slot)
  · have e : stressFlat A k i slot = fun _ _ => 0 := by
      funext ξ θ
      simp only [stressFlat, if_neg hi]
    rw [e]
    exact Good.zero

/-- **The stress representatives are in L²(Ω)** (given the BLOCKED `BaseLocOpen`). -/
theorem stress_memLp (hb' : BaseLocOpen) (A : TrialData.TrialArchive) (k : Fin 2) (i : ℕ) :
    MemLp (curlFn (stressFlat A k i)) 2 dx ∧ MemLp (velFn (stressFlat A k i)) 2 dx :=
  have hb := baseLoc_of_open hb'
  ⟨memLp_curl _ (good_stressFlat hb A k i 0),
    memLp_vel _ (good_stressFlat hb A k i 1) (good_stressFlat hb A k i 2)⟩

/-- **`rT` is the true feature**: the `toLp` of its two representatives. -/
theorem rT_eq (hb : BaseLocOpen) (A : TrialData.TrialArchive) (k i : ℕ) :
    rT A k i = WithLp.toLp 2
      ((stress_memLp hb A (if k = 0 then 0 else 1) i).1.toLp _,
        (stress_memLp hb A (if k = 0 then 0 else 1) i).2.toLp _) := by
  rw [rT, flatFeature, dif_pos (stress_memLp hb A _ i)]

end Stress
end Karman.Wake

#print axioms Karman.Wake.Stress.stress_memLp
#print axioms Karman.Wake.Stress.rT_eq
#print axioms Karman.Wake.Stress.loc_first
#print axioms Karman.Wake.Stress.memLp_curl
#print axioms Karman.Wake.Stress.memLp_vel
