import Karman.Statement
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Time translation of periodic fields in spacetime L² -/

namespace Karman.Wake
open MeasureTheory Set
open scoped Real

/-- A time shift preserves square integrability on a full period. -/
theorem time_shift_mem (f : ℝ → Field ℝ) (hp : Function.Periodic f (2 * π))
    (hf : MemLp (joint f) 2 spacetime) (θ : ℝ) :
    MemLp (joint fun t => f (t + θ)) 2 spacetime := by
  classical
  letI : SFinite dx := by unfold dx; infer_instance
  rw [spacetime, dτ, Measure.restrict_prod_eq_prod_univ] at hf
  -- Pull back the period slab and restrict to the part mapped inside it.
  have pull (a : ℝ) (S : Set (ℝ × Point)) (hS : MeasurableSet S)
      (ha : ∀ y ∈ S, y.1 ∈ Icc 0 (2 * π) → y.1 + a ∈ Icc 0 (2 * π)) :
      MemLp (joint fun t => f (t + a)) 2 (spacetime.restrict S) := by
    have h := ((measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id dx)).restrict_preimage
      (measurableSet_Icc.prod MeasurableSet.univ :
        MeasurableSet (Icc (0 : ℝ) (2 * π) ×ˢ (univ : Set Point)))
    rw [spacetime, dτ, Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict hS]
    refine (hf.comp_measurePreserving h).mono_measure ?_
    apply Measure.restrict_mono_set
    intro y hy
    exact ⟨ha y hy.1 hy.2.1, mem_univ _⟩
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2 * π by positivity) θ 0
  rw [zero_add] at hn
  let r := θ - n • (2 * π)
  have hr : r ∈ Ico 0 (2 * π) := hn
  -- Once the shifted time crosses the endpoint, subtract one period.
  let S := {y : ℝ × Point | y.1 + r ≤ 2 * π}
  have hS : MeasurableSet S := measurableSet_le (measurable_fst.add_const r) measurable_const
  have h₁ := pull r S hS fun _ hy ht => ⟨add_nonneg ht.1 hr.1, hy⟩
  have h₂ := pull (r - 2 * π) Sᶜ hS.compl fun y hy ht => by
    change ¬ y.1 + r ≤ 2 * π at hy
    rw [← add_sub_assoc]
    exact ⟨sub_nonneg.mpr (le_of_not_ge hy), sub_le_iff_le_add.mpr (add_le_add ht.2 hr.2.le)⟩
  have he : (fun t => f (t + (r - 2 * π))) = fun t => f (t + r) := by
    funext t
    rw [← add_sub_assoc, hp.sub_eq]
  rw [he] at h₂
  have h := MemLp.piecewise hS h₁ h₂
  rw [Set.piecewise_same] at h
  simpa only [r, ← add_sub_assoc, hp.sub_zsmul_eq] using h

#print axioms time_shift_mem

end Karman.Wake
