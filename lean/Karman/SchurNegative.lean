import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The negative half-line in the weighted Schur estimate, after reflection. -/

open MeasureTheory Set

namespace Karman.Wake

private noncomputable def negativeKernel (s : ℝ) : ℝ :=
  1 / (Real.sqrt (1 + s) * s ^ (0.75 : ℝ))

private theorem negativeKernel_compare {S : Set ℝ} (hS : MeasurableSet S)
    (hpos : ∀ s ∈ S, 0 < s) {p : ℝ} (hp : IntegrableOn (fun s : ℝ => s ^ p) S)
    (h : ∀ s : ℝ, 0 < s → negativeKernel s ≤ s ^ p) :
    IntegrableOn negativeKernel S ∧
      (∫ s in S, negativeKernel s) ≤ ∫ s in S, s ^ p := by
  have hm : Measurable negativeKernel := by unfold negativeKernel; fun_prop
  have hle (s : ℝ) (hs : s ∈ S) := h s (hpos s hs)
  have hi : IntegrableOn negativeKernel S := by
    refine Integrable.mono_nonneg hp hm.aestronglyMeasurable ?_
      (ae_restrict_of_forall_mem hS hle)
    refine ae_restrict_of_forall_mem hS fun s hs => ?_
    have hs' := hpos s hs
    unfold negativeKernel
    positivity
  exact ⟨hi, setIntegral_mono_on hi hp hS hle⟩

private theorem negativeKernel_bound :
    IntegrableOn negativeKernel (Ioi 0) ∧ (∫ s in Ioi 0, negativeKernel s) ≤ 8 := by
  have hnear : (-1 : ℝ) < -0.75 := by norm_num
  have hfar : (-1.25 : ℝ) < -1 := by norm_num
  have h₀ : IntegrableOn (fun s : ℝ => s ^ (-0.75 : ℝ)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' hnear).1
  have h₁ := integrableOn_Ioi_rpow_of_lt hfar zero_lt_one
  obtain ⟨i₀, b₀⟩ := negativeKernel_compare measurableSet_Ioc (fun _ hs => hs.1) h₀
    (by
      intro s hs
      rw [negativeKernel, one_div, Real.rpow_neg hs.le]
      exact inv_anti₀ (by positivity) (le_mul_of_one_le_left (by positivity)
        (Real.one_le_sqrt.mpr (le_add_of_nonneg_right hs.le))))
  obtain ⟨i₁, b₁⟩ := negativeKernel_compare measurableSet_Ioi
    (fun _ hs => zero_lt_one.trans hs) h₁ (by
      intro s hs
      rw [negativeKernel, one_div, Real.rpow_neg hs.le,
        show (1.25 : ℝ) = 1 / 2 + 0.75 by norm_num, Real.rpow_add hs, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)) (by positivity)))
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i₀ i₁]
  refine ⟨i₀.union i₁, (add_le_add b₀ b₁).trans ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hnear),
    integral_Ioi_rpow_of_lt hfar zero_lt_one, Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (by norm_num : (-0.75 : ℝ) + 1 ≠ 0)]
  norm_num

theorem schur_negative_integrable :
    IntegrableOn (fun s : ℝ => 1 / (Real.sqrt (1 + s) * s ^ (0.75 : ℝ))) (Ioi 0) :=
  negativeKernel_bound.1

theorem schur_negative :
    (∫ s in Ioi (0 : ℝ), 1 / (Real.sqrt (1 + s) * s ^ (0.75 : ℝ))) ≤ 8 :=
  negativeKernel_bound.2

#print axioms schur_negative_integrable
#print axioms schur_negative

end Karman.Wake
