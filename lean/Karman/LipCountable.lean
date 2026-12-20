import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Mean value inequality with a countable exceptional set

`notes/lean/rep-cartesian-plan.md`, step 2: a function continuous on a segment, differentiable with derivative at
most L off countably many points of it, is L-Lipschitz along the segment. Used for the gradient of the base stream,
which is C² off finitely many circles and rays.
-/

noncomputable section
namespace Karman.Wake
open Set MeasureTheory
open scoped Interval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- On [a, b]: continuity, and a derivative bounded by L off a countable set, give ‖f b − f a‖ ≤ L (b − a). -/
theorem norm_sub_le_off_countable [SecondCountableTopology F] {f : ℝ → F} {a b L : ℝ} (hab : a ≤ b)
    {s : Set ℝ} (hs : s.Countable) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b \ s, DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ L) :
    ‖f b - f a‖ ≤ L * (b - a) := by
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ s ∪ {a, b} :=
    measure_eq_zero_iff_ae_notMem.1 ((hs.union (toFinite _).countable).measure_zero _)
  have hbd : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι a b → ‖deriv f x‖ ≤ L := by
    filter_upwards [hnull] with x hx hxI
    rw [uIoc_of_le hab] at hxI
    have hxb : x ≠ b := fun h => hx (Or.inr (Or.inr h))
    exact (hd x ⟨⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩, fun h => hx (Or.inl h)⟩).2
  have hint : IntervalIntegrable (deriv f) volume a b := by
    refine (intervalIntegrable_iff).2 ?_
    refine Measure.integrableOn_of_bounded (M := L) ?_ (stronglyMeasurable_deriv f).aestronglyMeasurable ?_
    · rw [uIoc_of_le hab, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · rw [ae_restrict_iff' measurableSet_uIoc]; exact hbd
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hab hs hc
    (fun x hx => (hd x hx).1.hasDerivAt) hint
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae hbd).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.2 hab)]

/-- **Along a segment.** If g is continuous on [x, y] and, off countably many parameters t ∈ (0, 1), differentiable
at x + t(y − x) with ‖Dg‖ ≤ L, then ‖g y − g x‖ ≤ L ‖y − x‖. -/
theorem norm_sub_le_segment_off_countable [SecondCountableTopology F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → F} {x y : E} {L : ℝ} (hL : 0 ≤ L)
    {s : Set ℝ} (hs : s.Countable) (hc : ContinuousOn (fun t : ℝ => g (x + t • (y - x))) (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1 \ s, DifferentiableAt ℝ g (x + t • (y - x)) ∧
      ‖fderiv ℝ g (x + t • (y - x))‖ ≤ L) :
    ‖g y - g x‖ ≤ L * ‖y - x‖ := by
  set φ : ℝ → F := fun t => g (x + t • (y - x))
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := fun t => by
    simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id t) (y - x))
  have h := norm_sub_le_off_countable (f := φ) (L := L * ‖y - x‖) zero_le_one hs hc (fun t ht => by
    obtain ⟨hdg, hn⟩ := hd t ht
    have hφ : HasDerivAt φ (fderiv ℝ g (x + t • (y - x)) (y - x)) t :=
      HasFDerivAt.comp_hasDerivAt t hdg.hasFDerivAt (hline t)
    refine ⟨hφ.differentiableAt, ?_⟩
    rw [hφ.deriv]
    exact ((fderiv ℝ g _).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  have e1 : φ 1 = g y := by simp [φ]
  have e0 : φ 0 = g x := by simp [φ]
  rw [e1, e0, sub_zero, mul_one] at h
  exact h

end Karman.Wake

#print axioms Karman.Wake.norm_sub_le_off_countable
#print axioms Karman.Wake.norm_sub_le_segment_off_countable
