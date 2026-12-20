import Karman.Statement
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! # Uniqueness of the weak time derivative on spatial slices -/

namespace Karman.Wake
open MeasureTheory
open scoped Real ContDiff

/-- Equal time traces have equal weak derivatives, provided smooth periodic
tests distinguish scalar square-integrable functions on the period. -/
theorem dt_slice (a b : Oscillation) (ha : Y a) (hb : Y b)
    (he : ∀ᵐ x ∂dx, (fun t => (a.W t).u x) =ᵐ[dτ] (fun t => (b.W t).u x) ∧
      (∀ i, MemLp (fun t => a.dt t x i) 2 dτ) ∧ (∀ i, MemLp (fun t => b.dt t x i) 2 dτ))
    (hu : ∀ (f g : ℝ → ℝ), MemLp f 2 dτ → MemLp g 2 dτ →
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ (2*π) →
      (∫ t, φ t * f t ∂dτ) = (∫ t, φ t * g t ∂dτ)) → f =ᵐ[dτ] g) :
    ∀ᵐ t ∂dτ, a.dt t =ᵐ[dx] b.dt t := by
  letI : IsFiniteMeasure dτ := by unfold dτ; infer_instance
  letI : SFinite dx := by unfold dx; infer_instance
  have hslice : ∀ᵐ x ∂dx, ∀ᵐ t ∂dτ, a.dt t x = b.dt t x := by
    filter_upwards [he, ha.2.2.2.2.2.2.2, hb.2.2.2.2.2.2.2] with x hx hax hbx
    have hi (i : Idx) : ∀ᵐ t ∂dτ, a.dt t x i = b.dt t x i := by
      refine hu _ _ (hx.2.1 i) (hx.2.2 i) ?_
      intro φ hφ hp
      have hφ₂ : MemLp φ 2 dτ :=
        (memLp_two_iff_integrable_sq hφ.continuous.aestronglyMeasurable).mpr
          (hφ.continuous.pow 2).integrableOn_Icc
      have hw : (∫ t, deriv φ t • (a.W t).u x ∂dτ) =
          ∫ t, deriv φ t • (b.W t).u x ∂dτ := by
        apply integral_congr_ae
        filter_upwards [hx.1] with t ht using congrArg (deriv φ t • ·) ht
      rw [hax.2 φ hφ hp, hbx.2 φ hφ hp, neg_inj] at hw
      exact (eval_integral (f := fun t => φ t • a.dt t x)
        (fun j => hφ₂.integrable_mul (hx.2.1 j)) i).symm.trans <|
        (congrFun hw i).trans (eval_integral (f := fun t => φ t • b.dt t x)
          (fun j => hφ₂.integrable_mul (hx.2.2 j)) i)
    filter_upwards [ae_all_iff.mpr hi] with t ht using funext ht
  -- The equality set is only null measurable. Switch the order on a measurable
  -- subset which agrees with it almost everywhere in spacetime.
  have hm : NullMeasurableSet {y | joint a.dt y = joint b.dt y} (dτ.prod dx) :=
    ha.2.2.2.2.1.1.nullMeasurableSet_eq_fun hb.2.2.2.2.1.1
  obtain ⟨s, hs, hsm, hse⟩ := hm.exists_measurable_subset_ae_eq
  have hsw : ∀ᵐ x ∂dx, ∀ᵐ t ∂dτ, (t,x) ∈ s := by
    filter_upwards [hslice, Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hse)] with x hx heq
    filter_upwards [hx, heq] with t ht hst using hst.mpr ht
  have htx := (Measure.ae_ae_comm (μ := dτ) (ν := dx)
    (p := fun t x => (t,x) ∈ s) hsm).mpr hsw
  filter_upwards [htx] with t ht
  filter_upwards [ht] with x hx using hs hx

#print axioms dt_slice
end Karman.Wake
