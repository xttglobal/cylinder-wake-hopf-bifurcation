import Karman.CollarPrice
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Comparison on the omitted wake and the mean error bound -/

namespace Karman.Wake
open MeasureTheory Real Set

/-- The omitted wake, including the Schur cost of the collar, fits the mean allowance. -/
theorem mean_fix {l a b c d D : ℝ} (hl : 23.44 ≤ l)
    (ha : a^3 ≤ ∫ r in Ioi (1599:ℝ), 2*π/r^2)
    (hb : b^3 ≤ ∫ r in Ioi (1599:ℝ), ∫ θ : ℝ, algCube l r θ)
    (hc : c^3 ≤ (∫ s in Ioi (0:ℝ), ∫ θ : ℝ, outerCube l (1600+s) θ) +
      (∫ r in Ioc (1599:ℝ) 1600, ∫ θ : ℝ, collarCube l r θ))
    (hd : d ≤ 0.00122 * √(0.59 * π / √2) * √(20 / (4 * 8.58)) +
      0.26 * 4.1e-8 * (2 * π * 1600) ^ ((1 : ℝ) / 3))
    (hD : D ≤ d + 0.26 * (0.230 * a + 3.42 * b + 1.94 * c)) : D < 0.08 :=
  (hD.trans_lt (omitted_with_collar hl ha hb hc hd)).trans (by norm_num)

/-- An integrable radial bound on the angular support gives both integrability
facts needed to apply monotonicity to the iterated integral. -/
private theorem polar_mono {S : Set ℝ} (hS : MeasurableSet S)
    (F G : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (hw : IntegrableOn w S)
    (hF : ∀ r ∈ S, ∀ θ, 0 ≤ F r θ ∧ F r θ ≤ G r θ)
    (hG : Measurable (fun z : ℝ × ℝ => G z.1 z.2))
    (hbound : ∀ r ∈ S, ∀ θ, G r θ ≤ if |θ| ≤ π then w r else 0) :
    (∫ r in S, ∫ θ : ℝ, F r θ) ≤ ∫ r in S, ∫ θ : ℝ, G r θ := by
  have hθ : Integrable ((Icc (-π) π).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const measure_Icc_lt_top.ne)
  have hmem : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S).prod volume, z.1 ∈ S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS)
  have hi : Integrable (fun z : ℝ × ℝ => G z.1 z.2) ((volume.restrict S).prod volume) := by
    refine (Integrable.mul_prod hw hθ).mono_nonneg hG.aestronglyMeasurable ?_ ?_
    · filter_upwards [hmem] with z hz
      exact (hF z.1 hz z.2).1.trans (hF z.1 hz z.2).2
    · filter_upwards [hmem] with z hz
      simpa only [indicator, mem_Icc, ← abs_le, mul_ite, mul_one, mul_zero] using
        hbound z.1 hz z.2
  refine integral_mono_of_nonneg ?_ hi.integral_prod_left ?_
  · filter_upwards [ae_restrict_mem hS] with r hr
    exact integral_nonneg (fun θ => (hF r hr θ).1)
  · filter_upwards [ae_restrict_mem hS, hi.prod_right_ae] with r hr hi'
    exact integral_mono_of_nonneg (ae_of_all _ (fun θ => (hF r hr θ).1)) hi'
      (ae_of_all _ (fun θ => (hF r hr θ).2))

private theorem radial_sq (k : ℝ) :
    IntegrableOn (fun r : ℝ => k / r^2) (Ioi 1599) := by
  have hp : (-2 : ℝ) < -1 := by norm_num
  have hr : (0 : ℝ) < 1599 := by norm_num
  refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hp hr).const_mul k) ?_ measurableSet_Ioi
  intro r h
  simp only [rpow_neg (hr.trans h).le, rpow_two, div_eq_mul_inv]

private theorem outer_decay {l : ℝ} (hl : 0 < l) (s : ℝ) (hs : 0 < s) (θ : ℝ) :
    outerCube l (1600+s) θ ≤ if |θ| ≤ π then exp (-(3*l/2)*s) else 0 := by
  unfold outerCube
  split
  · rename_i h
    rw [if_pos h.1]
    have hy : l*s/2 ≤ polarY l (1600+s) θ ^ 2 := by
      rw [polarY, sq_sqrt']
      exact le_max_of_le_left (by simpa only [add_sub_cancel_left] using wake_angle_down hl h.2)
    apply (div_le_self (exp_pos _).le (one_le_sqrt.mpr (by linarith : 1 ≤ 1600+s))).trans
    exact exp_le_exp.mpr (by linarith only [hy])
  · split <;> positivity

/-- Transfer the three cubic bounds by comparison only on their respective
radial domains. The explicit majorants are integrable there. -/
theorem mean_ring {l : ℝ} (hl : 23.44 ≤ l)
    (f g h : ℝ → ℝ → ℝ) (t : ℝ → ℝ) (a b c : ℝ)
    (ha : a^3 ≤ ∫ r in Ioi (1599:ℝ), t r)
    (hb : b^3 ≤ ∫ r in Ioi (1599:ℝ), ∫ θ : ℝ, f r θ)
    (hc : c^3 ≤ (∫ s in Ioi (0:ℝ), ∫ θ : ℝ, g (1600+s) θ) +
      (∫ r in Ioc (1599:ℝ) 1600, ∫ θ : ℝ, h r θ))
    (ht : ∀ r ∈ Ioi (1599:ℝ), 0 ≤ t r ∧ t r ≤ 2*π/r^2)
    (hf : ∀ r ∈ Ioi (1599:ℝ), ∀ θ, 0 ≤ f r θ ∧ f r θ ≤ algCube l r θ)
    (hg : ∀ r ∈ Ioi (1600:ℝ), ∀ θ, 0 ≤ g r θ ∧ g r θ ≤ outerCube l r θ)
    (hh : ∀ r ∈ Ioc (1599:ℝ) 1600, ∀ θ, 0 ≤ h r θ ∧ h r θ ≤ collarCube l r θ) :
    a^3 ≤ (∫ r in Ioi (1599:ℝ), 2*π/r^2) ∧
    b^3 ≤ (∫ r in Ioi (1599:ℝ), ∫ θ : ℝ, algCube l r θ) ∧
    c^3 ≤ (∫ s in Ioi (0:ℝ), ∫ θ : ℝ, outerCube l (1600+s) θ) +
      (∫ r in Ioc (1599:ℝ) 1600, ∫ θ : ℝ, collarCube l r θ) := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  refine ⟨ha.trans ?_, hb.trans ?_, hc.trans (add_le_add ?_ ?_)⟩
  · exact setIntegral_mono_of_nonneg (fun r hr => (ht r hr).1)
      (fun r hr => (ht r hr).2) (radial_sq (2*π))
  · refine polar_mono measurableSet_Ioi f (algCube l) _ (radial_sq 1) hf ?_ ?_
    · unfold algCube polarY
      refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
      fun_prop
    · intro r _ θ
      unfold algCube
      split
      · have hx : 1 ≤ 1 + 2 * polarY l r θ ^ 2 := le_add_of_nonneg_right (by positivity)
        exact div_le_div_of_nonneg_right
          (div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le hx (one_le_sqrt.mpr hx)))
          (sq_nonneg r)
      · exact le_rfl
  · refine polar_mono measurableSet_Ioi (fun s => g (1600+s)) (fun s => outerCube l (1600+s))
      _ (integrableOn_exp_mul_Ioi (neg_neg_of_pos (by positivity : 0 < 3*l/2)) 0)
      (fun s hs => hg _ (mem_Ioi.mpr (lt_add_of_pos_right (1600:ℝ) (mem_Ioi.mp hs))))
      ?_ (outer_decay hp)
    unfold outerCube polarY
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    rw [setOf_and]
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  · refine polar_mono measurableSet_Ioc h (collarCube l) (fun _ => 1)
      (integrableOn_const measure_Ioc_lt_top.ne) hh ?_ ?_
    · unfold collarCube polarY
      refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
      fun_prop
    · intro r hr θ
      unfold collarCube
      split
      · apply (div_le_self (exp_pos _).le (one_le_sqrt.mpr (by linarith [hr.2] : 1 ≤ 3200-r))).trans
        exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      · exact le_rfl

#print axioms mean_fix
#print axioms mean_ring

end Karman.Wake
