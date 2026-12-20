import Karman.ZDensity7

/-!
# Z-density: the theorem

`h1Approx_of_first_order` and `h1Approx_of_Z` (`../notes/lean/z-density-spec.md`, steps 1–6).
-/

noncomputable section
namespace Karman.Wake.ZDens
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal

lemma eLpNorm_ind_mul {f : Point → ℂ} {S : Set Point} (hS : MeasurableSet S) {C : ℝ} (hC : 0 ≤ C) :
    eLpNorm (S.indicator fun x => C * ‖f x‖) 2 dx = ENNReal.ofReal C * eLpNorm f 2 (dx.restrict S) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS]
  have : (fun x => C * ‖f x‖) = C • fun x => ‖f x‖ := rfl
  rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_of_nonneg hC]

lemma eLpNorm_ind_mul' {E : Type} [NormedAddCommGroup E] {f : Point → E} {S : Set Point}
    (hS : MeasurableSet S) {C : ℝ} (hC : 0 ≤ C) :
    eLpNorm (S.indicator fun x => C * ‖f x‖) 2 dx = ENNReal.ofReal C * eLpNorm f 2 (dx.restrict S) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS]
  have : (fun x => C * ‖f x‖) = C • fun x => ‖f x‖ := rfl
  rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_of_nonneg hC]

lemma eLpNorm_ind {E : Type} [NormedAddCommGroup E] {f : Point → E} {S : Set Point} (hS : MeasurableSet S) :
    eLpNorm (S.indicator fun x => ‖f x‖) 2 dx = eLpNorm f 2 (dx.restrict S) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS, eLpNorm_norm]

lemma eLpNorm_add3_le {f g h : Point → ℝ} (hf : AEStronglyMeasurable f dx)
    (hg : AEStronglyMeasurable g dx) (hh : AEStronglyMeasurable h dx) :
    eLpNorm (fun x => f x + g x + h x) 2 dx ≤ eLpNorm f 2 dx + eLpNorm g 2 dx + eLpNorm h 2 dx :=
  (eLpNorm_add_le (hf.add hg) hh (by norm_num)).trans
    (add_le_add (eLpNorm_add_le hf hg (by norm_num)) le_rfl)

lemma eLpNorm_add4_le {f g h k : Point → ℝ} (hf : AEStronglyMeasurable f dx)
    (hg : AEStronglyMeasurable g dx) (hh : AEStronglyMeasurable h dx) (hk : AEStronglyMeasurable k dx) :
    eLpNorm (fun x => f x + g x + h x + k x) 2 dx ≤
      eLpNorm f 2 dx + eLpNorm g 2 dx + eLpNorm h 2 dx + eLpNorm k 2 dx :=
  (eLpNorm_add_le ((hf.add hg).add hh) hk (by norm_num)).trans
    (add_le_add (eLpNorm_add3_le hf hg hh) le_rfl)

/-- **Steps 4–6.** Tests approximate a first-order Z-jet in H¹, with explicit ε/2. -/
theorem cut_approx {v : Jet ℂ} (hu : MemLp v.u 2 dx) (hd : ∀ i, MemLp (v.d i) 2 dx)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ φ : Field ℂ, Test φ ∧ ∀ i, lpNorm (v.d i - partialD i φ) 2 dx < ε)
    (htr : Trace v 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : Field ℂ, Test ψ ∧ (∀ i, eLpNorm (v.d i - partialD i ψ) 2 dx ≤ ENNReal.ofReal (ε / 2)) ∧
      eLpNorm (v.u - ψ) 2 dx ≤ ENNReal.ofReal (ε / 2) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_K1
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_K2
  set M : ℝ := 1 + 16 * K₁ + 24 * K₂ with hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : M ≠ 0 := by linarith
  set η : ℝ := ε / (4 * M) with hη
  have hη0 : 0 < η := by positivity
  have hMη : η + 16 * K₁ * η + 24 * K₂ * η = ε / 4 := by
    have : M * η = ε / 4 := by rw [hη]; field_simp; try ring
    rw [← this, hM]; ring
  have hK₁η : 0 ≤ K₁ * η := mul_nonneg hK₁0 hη0.le
  have hK₂η : 0 ≤ K₂ * η := mul_nonneg hK₂0 hη0.le
  -- the radius
  have hev : ∀ᶠ n : ℕ in atTop, eLpNorm v.u 2 (dx.restrict (ext n)) ≤ ENNReal.ofReal η ∧
      (∀ i, eLpNorm (v.d i) 2 (dx.restrict (ext n)) ≤ ENNReal.ofReal η) ∧ 2 ≤ n := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη0
    filter_upwards [(tendsto_tail hu).eventually (ge_mem_nhds hpos),
      (tendsto_tail (hd 0)).eventually (ge_mem_nhds hpos),
      (tendsto_tail (hd 1)).eventually (ge_mem_nhds hpos), eventually_ge_atTop 2] with n h0 h1 h2 h3
    refine ⟨h0, fun i => ?_, h3⟩
    fin_cases i
    · exact h1
    · exact h2
  obtain ⟨n, hT0, hTd, hn2⟩ := hev.exists
  set R : ℝ := (n : ℝ) with hRdef
  have hR : 1 < R := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hR0 : 0 < R := by linarith
  have hRne : R ≠ 0 := hR0.ne'
  have hRinv : 1 / R ≤ 1 := by rw [div_le_one hR0]; linarith
  -- the approximating test
  set ρ' : ℝ := (2 * R + 1) * (1 + Real.log (2 * R + 1)) with hρ'
  have hρ'0 : 0 ≤ ρ' := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * R + 1 by linarith)
    exact mul_nonneg (by linarith) (by linarith)
  set δ : ℝ := min (ε / 4) (η / (ρ' + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos hη0 (by linarith))
  have hδ4 : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨φ, hφ, hφd, hφw⟩ := weighted_approx hd happ htr (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ0)
  have hL : eLpNorm (v.u - φ) 2 (dx.restrict (rdisc (2 * R + 1))) ≤ ENNReal.ofReal η := by
    refine (eLpNorm_rdisc_le_μw (by linarith) _).trans ?_
    refine (mul_le_mul_left' hφw.le (ENNReal.ofReal ρ')).trans ?_
    rw [← ENNReal.ofReal_mul hρ'0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : δ ≤ η / (ρ' + 1) := min_le_right _ _
    have h2 : ρ' * (η / (ρ' + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hρ'0).trans h2
  have hA_sub_B : Acl R ⊆ rdisc (2 * R + 1) := fun x hx => by
    show radius x < 2 * R + 1; linarith [hx.2]
  have hA_sub_E : Acl R ⊆ ext R := fun x hx => hx.1
  have hP : eLpNorm φ 2 (dx.restrict (Acl R)) ≤ ENNReal.ofReal η + ENNReal.ofReal η := by
    have e : eLpNorm φ 2 (dx.restrict (Acl R)) = eLpNorm (v.u - (v.u - φ)) 2 (dx.restrict (Acl R)) := by
      rw [sub_sub_cancel]
    rw [e]
    refine (eLpNorm_sub_le hu.1.restrict (hu.1.sub (VK.memLp_test hφ).1).restrict (by norm_num)).trans ?_
    refine add_le_add ?_ ?_
    · exact (eLpNorm_mono_measure _ (Measure.restrict_mono hA_sub_E le_rfl)).trans hT0
    · exact (eLpNorm_mono_measure _ (Measure.restrict_mono hA_sub_B le_rfl)).trans hL
  obtain ⟨c, hc⟩ := eLpNorm_stream_le hφ hR
  have hsP : eLpNorm (fun x => stream φ x - c) 2 (dx.restrict (Acl R)) ≤
      ENNReal.ofReal (12 * R) * (ENNReal.ofReal η + ENNReal.ofReal η) :=
    hc.trans (mul_le_mul_left' hP _)
  have hsc : Continuous fun x => stream φ x - c :=
    (contDiff_stream hφ.1 (sol_of_test hφ)).continuous.sub continuous_const
  have hηη : ENNReal.ofReal η + ENNReal.ofReal η = ENNReal.ofReal (η + η) :=
    (ENNReal.ofReal_add hη0.le hη0.le).symm
  refine ⟨cutField φ R c, test_cutField hφ hR c, fun j => ?_, ?_⟩
  · -- the gradient
    refine (eLpNorm_mono_real (pw_d v hφ hR hK₁ hK₂ c j)).trans ?_
    refine (eLpNorm_add4_le ((hd j).1.sub (memLp_partialD_ctest (test_ctest hφ) j).1).norm
      ((hd j).1.norm.indicator (measurableSet_ext R))
      ((hφ.1.continuous.norm.const_mul _).aestronglyMeasurable.indicator (measurableSet_Acl R))
      ((hsc.norm.const_mul _).aestronglyMeasurable.indicator (measurableSet_Acl R))).trans ?_
    rw [eLpNorm_norm, eLpNorm_ind (measurableSet_ext R),
      eLpNorm_ind_mul' (measurableSet_Acl R) (by positivity),
      eLpNorm_ind_mul' (measurableSet_Acl R) (by positivity)]
    have a1 : ENNReal.ofReal (2 * K₁ / R) * eLpNorm φ 2 (dx.restrict (Acl R)) ≤
        ENNReal.ofReal (2 * K₁ / R * (η + η)) := by
      rw [ENNReal.ofReal_mul (by positivity), ← hηη]
      exact mul_le_mul_left' hP _
    have a2 : ENNReal.ofReal (K₂ / R ^ 2) * eLpNorm (fun x => stream φ x - c) 2 (dx.restrict (Acl R)) ≤
        ENNReal.ofReal (K₂ / R ^ 2 * (12 * R * (η + η))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← hηη]
      exact mul_le_mul_left' hsP _
    refine (add_le_add (add_le_add (add_le_add (hφd j).le (hTd j)) a1) a2).trans ?_
    rw [← ENNReal.ofReal_add hδ0.le hη0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 2 * K₁ / R * (η + η) = 4 * (K₁ * η) * (1 / R) := by ring
    have e2 : K₂ / R ^ 2 * (12 * R * (η + η)) = 24 * (K₂ * η) * (1 / R) := by field_simp; try ring
    rw [e1, e2]
    have f1 : 4 * (K₁ * η) * (1 / R) ≤ 4 * (K₁ * η) := mul_le_of_le_one_right (by positivity) hRinv
    have f2 : 24 * (K₂ * η) * (1 / R) ≤ 24 * (K₂ * η) := mul_le_of_le_one_right (by positivity) hRinv
    linarith
  · -- the velocity
    refine (eLpNorm_mono_real (pw_u v hR hK₁ c)).trans ?_
    refine (eLpNorm_add3_le ((hu.1.sub (VK.memLp_test hφ).1).norm.indicator (measurableSet_rdisc _))
      (hu.1.norm.indicator (measurableSet_ext R))
      ((hsc.norm.const_mul _).aestronglyMeasurable.indicator (measurableSet_Acl R))).trans ?_
    rw [eLpNorm_ind (measurableSet_rdisc _), eLpNorm_ind (measurableSet_ext R),
      eLpNorm_ind_mul' (measurableSet_Acl R) (by positivity)]
    have a3 : ENNReal.ofReal (K₁ / R) * eLpNorm (fun x => stream φ x - c) 2 (dx.restrict (Acl R)) ≤
        ENNReal.ofReal (K₁ / R * (12 * R * (η + η))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← hηη]
      exact mul_le_mul_left' hsP _
    refine (add_le_add (add_le_add hL hT0) a3).trans ?_
    rw [← ENNReal.ofReal_add hη0.le hη0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : K₁ / R * (12 * R * (η + η)) = 24 * (K₁ * η) := by field_simp; try ring
    rw [e1]
    linarith

/-- **Z-density, first-order form.** -/
theorem h1Approx_of_first_order {v : Jet ℂ} (hu : MemLp v.u 2 dx) (hd : ∀ i, MemLp (v.d i) 2 dx)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ φ : Field ℂ, Test φ ∧ ∀ i, lpNorm (v.d i - partialD i φ) 2 dx < ε)
    (htr : Trace v 0) : VK.H1Approx v := by
  refine ⟨hu, hd, fun ε hε => ?_⟩
  obtain ⟨ψ, hψ, hψd, hψu⟩ := cut_approx hu hd happ htr ε hε
  have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
  refine ⟨ψ, hψ, fun i => ?_, ?_⟩
  · have hm : MemLp (v.d i - partialD i ψ) 2 dx := (hd i).sub (memLp_partialD_ctest (test_ctest hψ) i)
    rw [← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_lpNorm hm]
    exact lt_of_le_of_lt (hψd i) hlt
  · have hm : MemLp (v.u - ψ) 2 dx := hu.sub (VK.memLp_test hψ)
    rw [← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_lpNorm hm]
    exact lt_of_le_of_lt hψu hlt

/-- **Z-density.** Every jet of the operator domain Z is an H¹ limit of test fields. -/
theorem h1Approx_of_Z {v : Jet ℂ} (hz : Z v) : VK.H1Approx v :=
  h1Approx_of_first_order hz.2.1 hz.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2

#print axioms h1Approx_of_first_order
#print axioms h1Approx_of_Z

end Karman.Wake.ZDens
