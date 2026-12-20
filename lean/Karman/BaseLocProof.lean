import Karman.StressColumns

/-! # Toward `Stress.BaseLoc`: the first-derivative base fields on the half strip

`Stress.BaseLoc` (`StressL2.lean`) asks that the fields `progField m`, 2 ≤ m < 12, be jointly measurable and
bounded on 0 < ξ ≤ ξL, θ ∈ [0, π]. Proved here, for every real l:

* `baseFlat_eq`: for ξ > 0 and θ ∈ [0, π], `baseFlat l ξ θ = e^ξ sin θ + matched l ξ θ`.
* `baseXi_eq`, `baseTh_eq`: on the open strip, off the seam lines of `matched_tame`, Ψ_ξ and Ψ_θ are
  e^ξ sin θ + ∂_ξ p and e^ξ cos θ + ∂_θ p, with p = `matched l`. The partials of p are the Fréchet derivative of
  p applied to (1,0) and (0,1).
* `baseXi_bound`, `baseTh_bound`: |e^{−ξ}Ψ_ξ|, |e^{−ξ}Ψ_θ| ≤ 1 + `matchedConst l` there, for every ξ > 0.
* `ae_off_seams`: the seam lines form a null set of ℝ × ℝ.
* `progField_first_ae`: for m ∈ {2, 3, 5, 6} there is C with ‖progField m (ξ, θ)‖ ≤ C for a.e. (ξ, θ) in the open
  strip (no upper limit on ξ needed).

Not proved: joint measurability of the `deriv`-defined fields, the second derivatives (m = 4, 9) and the
λ-derivatives (m = 7..11); see `notes/lean/base-complex-done.md`, Round 3.
-/

noncomputable section
namespace Karman.Wake.Stress
open MeasureTheory Set Filter Real Karman.Wake.BaseBound
open scoped Topology

lemma baseFlat_eq (l : ℝ) {ξ θ : ℝ} (hξ : 0 < ξ) (hθ : θ ∈ Icc 0 π) :
    baseFlat l ξ θ = exp ξ * sin θ + Base.matched l ξ θ := by
  have hr : √((exp ξ * cos θ) ^ 2 + (exp ξ * sin θ) ^ 2) = exp ξ := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    exact sqrt_sq (exp_pos ξ).le
  have h1 : ¬ exp ξ ≤ 1 := by
    have := add_one_lt_exp hξ.ne'
    exact not_le.2 (by linarith)
  have hs : ¬ exp ξ * sin θ < 0 :=
    not_lt.2 (mul_nonneg (exp_pos ξ).le (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2))
  unfold baseFlat baseStream
  dsimp only
  rw [hr, if_neg h1, mul_div_cancel_left₀ _ (exp_pos ξ).ne', arccos_cos hθ.1 hθ.2, log_exp, if_neg hs]

/-- The perturbation stream as a function on the plane. -/
def pm (l : ℝ) : ℝ × ℝ → ℝ := fun q => Base.matched l q.1 q.2

lemma norm_apply_unit_le (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) (hv : ‖v‖ = 1) : |L v| ≤ ‖L‖ := by
  have := L.le_opNorm v
  rw [hv, mul_one, Real.norm_eq_abs] at this
  exact this

lemma norm_e1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
lemma norm_e2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp

theorem baseXi_eq (l : ℝ) {ξ θ : ℝ} (hq : (ξ, θ) ∈ strip) (hd : DifferentiableAt ℝ (pm l) (ξ, θ)) :
    baseXi l ξ θ = exp ξ * sin θ + fderiv ℝ (pm l) (ξ, θ) ((1 : ℝ), (0 : ℝ)) := by
  have hline : HasDerivAt (fun s : ℝ => (s, θ)) ((1 : ℝ), (0 : ℝ)) ξ :=
    (hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ θ)
  have hM : HasDerivAt (fun s => Base.matched l s θ) (fderiv ℝ (pm l) (ξ, θ) ((1 : ℝ), (0 : ℝ))) ξ := by
    have h := hd.hasFDerivAt.comp_hasDerivAt ξ hline
    exact h
  have hE : HasDerivAt (fun s => exp s * sin θ) (exp ξ * sin θ) ξ := (hasDerivAt_exp ξ).mul_const _
  have hloc : (fun s => baseFlat l s θ) =ᶠ[𝓝 ξ] fun s => exp s * sin θ + Base.matched l s θ := by
    filter_upwards [lt_mem_nhds hq.1] with s hs
    exact baseFlat_eq l hs ⟨hq.2.1.le, hq.2.2.le⟩
  exact ((hE.add hM).congr_of_eventuallyEq hloc).deriv

theorem baseTh_eq (l : ℝ) {ξ θ : ℝ} (hq : (ξ, θ) ∈ strip) (hd : DifferentiableAt ℝ (pm l) (ξ, θ)) :
    baseTh l ξ θ = exp ξ * cos θ + fderiv ℝ (pm l) (ξ, θ) ((0 : ℝ), (1 : ℝ)) := by
  have hline : HasDerivAt (fun t : ℝ => (ξ, t)) ((0 : ℝ), (1 : ℝ)) θ :=
    (hasDerivAt_const θ ξ).prodMk (hasDerivAt_id θ)
  have hM : HasDerivAt (fun t => Base.matched l ξ t) (fderiv ℝ (pm l) (ξ, θ) ((0 : ℝ), (1 : ℝ))) θ := by
    have h := hd.hasFDerivAt.comp_hasDerivAt θ hline
    exact h
  have hE : HasDerivAt (fun t => exp ξ * sin t) (exp ξ * cos θ) θ := (hasDerivAt_sin θ).const_mul _
  have hloc : (fun t => baseFlat l ξ t) =ᶠ[𝓝 θ] fun t => exp ξ * sin t + Base.matched l ξ t := by
    filter_upwards [lt_mem_nhds hq.2.1, gt_mem_nhds hq.2.2] with t h1 h2
    exact baseFlat_eq l hq.1 ⟨h1.le, h2.le⟩
  exact ((hE.add hM).congr_of_eventuallyEq hloc).deriv

/-- Off the seams of `matched_tame`: |e^{−ξ}Ψ_ξ| ≤ 1 + C and |e^{−ξ}Ψ_θ| ≤ 1 + C. -/
theorem base_first_bound (l : ℝ) {ξ θ : ℝ} (hq : (ξ, θ) ∈ strip) (h1 : ξ ∉ seamXi l)
    (h2 : θ ∉ seamTheta l) :
    |exp (-ξ) * baseXi l ξ θ| ≤ 1 + matchedConst l ∧ |exp (-ξ) * baseTh l ξ θ| ≤ 1 + matchedConst l := by
  obtain ⟨hd, -, hD⟩ := (matchedConst_spec l).2 (ξ, θ) hq h1 h2
  have hd' : DifferentiableAt ℝ (pm l) (ξ, θ) := hd
  have hD' : ‖fderiv ℝ (pm l) (ξ, θ)‖ ≤ matchedConst l * exp ξ := by
    have := hD; simp only [one_mul] at this; exact this
  have he : exp (-ξ) * exp ξ = 1 := by rw [← exp_add]; simp
  have hepos : 0 < exp (-ξ) := exp_pos _
  have key : ∀ (a : ℝ) (v : ℝ × ℝ), ‖v‖ = 1 → |a| ≤ 1 →
      |exp (-ξ) * (exp ξ * a + fderiv ℝ (pm l) (ξ, θ) v)| ≤ 1 + matchedConst l := by
    intro a v hv ha
    have hL := (norm_apply_unit_le _ v hv).trans hD'
    rw [abs_mul, abs_of_pos hepos]
    calc exp (-ξ) * |exp ξ * a + fderiv ℝ (pm l) (ξ, θ) v|
        ≤ exp (-ξ) * (exp ξ * 1 + matchedConst l * exp ξ) := by
          refine mul_le_mul_of_nonneg_left ?_ hepos.le
          refine (abs_add_le _ _).trans (add_le_add ?_ hL)
          rw [abs_mul, abs_of_pos (exp_pos ξ)]
          exact mul_le_mul_of_nonneg_left ha (exp_pos ξ).le
      _ = (exp (-ξ) * exp ξ) * (1 + matchedConst l) := by ring
      _ = 1 + matchedConst l := by rw [he, one_mul]
  refine ⟨?_, ?_⟩
  · rw [baseXi_eq l hq hd']; exact key _ _ norm_e1 (abs_sin_le_one θ)
  · rw [baseTh_eq l hq hd']; exact key _ _ norm_e2 (abs_cos_le_one θ)

/-- The seam lines are null in the plane. -/
theorem ae_off_seams (S T : Finset ℝ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ∉ S ∧ p.2 ∉ T := by
  have h1 : volume {p : ℝ × ℝ | p.1 ∈ (S : Set ℝ)} = 0 := by
    have e : {p : ℝ × ℝ | p.1 ∈ (S : Set ℝ)} = (S : Set ℝ) ×ˢ (univ : Set ℝ) := by ext p; simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, S.finite_toSet.measure_zero, zero_mul]
  have h2 : volume {p : ℝ × ℝ | p.2 ∈ (T : Set ℝ)} = 0 := by
    have e : {p : ℝ × ℝ | p.2 ∈ (T : Set ℝ)} = (univ : Set ℝ) ×ˢ (T : Set ℝ) := by ext p; simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, T.finite_toSet.measure_zero, mul_zero]
  have a1 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ∉ S :=
    ae_iff.2 (by simpa using h1)
  have a2 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ∉ T :=
    ae_iff.2 (by simpa using h2)
  filter_upwards [a1, a2] with p hp1 hp2
  exact ⟨hp1, hp2⟩

/-- **The first-derivative base fields f₂, f₃, f₅, f₆ are a.e. bounded on the open half strip.** -/
theorem progField_first_ae (m : ℕ) (hm : m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 6) :
    ∃ C, ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ strip → ‖progField m p.1 p.2‖ ≤ C := by
  refine ⟨1 + matchedConst LC, ?_⟩
  filter_upwards [ae_off_seams (seamXi LC) (seamTheta LC)] with p hp hps
  obtain ⟨b1, b2⟩ := base_first_bound LC (show (p.1, p.2) ∈ strip from hps) hp.1 hp.2
  have hξ : 0 < p.1 := hps.1
  have hle : exp (-2 * p.1) ≤ exp (-p.1) := exp_le_exp.2 (by linarith)
  have h2 : ∀ X : ℝ, |exp (-p.1) * X| ≤ 1 + matchedConst LC →
      |exp (-2 * p.1) * X| ≤ 1 + matchedConst LC := fun X hX => by
    refine le_trans ?_ hX
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hpf : ∀ m', 2 ≤ m' → m' ≤ 6 → progField m' p.1 p.2 = ((baseFieldAt LC m' p.1 p.2 : ℝ) : ℂ) :=
    fun m' h2' h6 => by
      unfold progField
      rw [if_neg (by omega), if_neg (by omega), if_pos h6]
  rcases hm with rfl | rfl | rfl | rfl
  · rw [hpf 2 le_rfl (by norm_num), Complex.norm_real, Real.norm_eq_abs]
    simpa [baseFieldAt] using h2 _ b1
  · rw [hpf 3 (by norm_num) (by norm_num), Complex.norm_real, Real.norm_eq_abs]
    simpa [baseFieldAt] using h2 _ b2
  · rw [hpf 5 (by norm_num) (by norm_num), Complex.norm_real, Real.norm_eq_abs]
    simpa [baseFieldAt] using b1
  · rw [hpf 6 (by norm_num) (by norm_num), Complex.norm_real, Real.norm_eq_abs]
    simpa [baseFieldAt] using b2

/-! ## A.e.-measurability on the strip -/

theorem aemeasurable_baseXi_baseTh (l : ℝ) :
    AEMeasurable (fun p : ℝ × ℝ => baseXi l p.1 p.2) (volume.restrict strip) ∧
      AEMeasurable (fun p : ℝ × ℝ => baseTh l p.1 p.2) (volume.restrict strip) := by
  have hX : Measurable (fun p : ℝ × ℝ => exp p.1 * sin p.2 + fderiv ℝ (pm l) p ((1 : ℝ), (0 : ℝ))) :=
    ((measurable_exp.comp measurable_fst).mul (measurable_sin.comp measurable_snd)).add
      (measurable_fderiv_apply_const ℝ (pm l) _)
  have hT : Measurable (fun p : ℝ × ℝ => exp p.1 * cos p.2 + fderiv ℝ (pm l) p ((0 : ℝ), (1 : ℝ))) :=
    ((measurable_exp.comp measurable_fst).mul (measurable_cos.comp measurable_snd)).add
      (measurable_fderiv_apply_const ℝ (pm l) _)
  have hae : ∀ᵐ p ∂(volume.restrict strip), p ∈ strip ∧ p.1 ∉ seamXi l ∧ p.2 ∉ seamTheta l := by
    rw [ae_restrict_iff' isOpen_strip.measurableSet]
    filter_upwards [ae_off_seams (seamXi l) (seamTheta l)] with p hp hps
    exact ⟨hps, hp⟩
  have hdiff : ∀ p : ℝ × ℝ, p ∈ strip → p.1 ∉ seamXi l → p.2 ∉ seamTheta l →
      DifferentiableAt ℝ (pm l) (p.1, p.2) := fun p hp h1 h2 =>
    ((matchedConst_spec l).2 (p.1, p.2) hp h1 h2).1
  refine ⟨hX.aemeasurable.congr ?_, hT.aemeasurable.congr ?_⟩
  · filter_upwards [hae] with p ⟨hp, h1, h2⟩
    exact (baseXi_eq l (show (p.1, p.2) ∈ strip from hp) (hdiff p hp h1 h2)).symm
  · filter_upwards [hae] with p ⟨hp, h1, h2⟩
    exact (baseTh_eq l (show (p.1, p.2) ∈ strip from hp) (hdiff p hp h1 h2)).symm

theorem aemeasurable_progField_first (m : ℕ) (hm : m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 6) :
    AEMeasurable (fun p : ℝ × ℝ => progField m p.1 p.2) (volume.restrict strip) := by
  obtain ⟨hX, hT⟩ := aemeasurable_baseXi_baseTh LC
  have e2 : Measurable (fun p : ℝ × ℝ => exp (-2 * p.1)) :=
    measurable_exp.comp (measurable_const.mul measurable_fst)
  have e1 : Measurable (fun p : ℝ × ℝ => exp (-p.1)) := measurable_exp.comp measurable_fst.neg
  have hc := Complex.measurable_ofReal
  rcases hm with rfl | rfl | rfl | rfl
  · refine (hc.comp_aemeasurable (e2.aemeasurable.mul hX)).congr (Eventually.of_forall fun p => ?_)
    simp [progField, baseFieldAt]
  · refine (hc.comp_aemeasurable (e2.aemeasurable.mul hT)).congr (Eventually.of_forall fun p => ?_)
    simp [progField, baseFieldAt]
  · refine (hc.comp_aemeasurable (e1.aemeasurable.mul hX)).congr (Eventually.of_forall fun p => ?_)
    simp [progField, baseFieldAt]
  · refine (hc.comp_aemeasurable (e1.aemeasurable.mul hT)).congr (Eventually.of_forall fun p => ?_)
    simp [progField, baseFieldAt]

end Karman.Wake.Stress

#print axioms Karman.Wake.Stress.baseFlat_eq
#print axioms Karman.Wake.Stress.base_first_bound
#print axioms Karman.Wake.Stress.ae_off_seams
#print axioms Karman.Wake.Stress.progField_first_ae
#print axioms Karman.Wake.Stress.aemeasurable_progField_first
