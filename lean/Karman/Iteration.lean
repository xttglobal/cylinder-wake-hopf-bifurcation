import Karman.SteadyBox
import Karman.TwoBlock
import Karman.Statement

namespace Karman.Wake

open MeasureTheory

/-- Rounding each coefficient up preserves both bounds on nonnegative increments. -/
private theorem majorize_rows {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c ≤ Jxx * a + Jxm * b ∧ d ≤ Jmx * a + Jmm * b) :
    c ≤ 0.006892 * a + 0.019321 * b ∧ d ≤ 0.457515 * a + 0.987395 * b := by
  obtain ⟨_, _, _, hxx, hxm, hmx, hmm, _⟩ := steady_box
  exact ⟨h.1.trans (add_le_add (mul_le_mul_of_nonneg_right hxx ha)
      (mul_le_mul_of_nonneg_right hxm hb)),
    h.2.trans (add_le_add (mul_le_mul_of_nonneg_right hmx ha)
      (mul_le_mul_of_nonneg_right hmm hb))⟩

/-- The steady map preserves the prescribed box and has a unique fixed point in it. -/
theorem steady_iteration {A : Type} [MetricSpace A] (U V : A → A → ℝ) (o : A) (F : A → A)
    (hd : ∀ x y, dist x y = max (50 * U x y) (V x y))
    (hu : ∀ x y, 0 ≤ U x y) (hv : ∀ x y, 0 ≤ V x y)
    (s : Set A) (hs : IsComplete s) (ho : o ∈ s)
    (hb : ∀ x, x ∈ s ↔ U x o ≤ 0.0000000133 ∧ V x o ≤ 0.00000087)
    (hf : ∀ x ∈ s, U (F x) o ≤ boxX ∧ V (F x) o ≤ boxM)
    (hΔ : ∀ x ∈ s, ∀ y ∈ s, U (F x) (F y) ≤ Jxx * U x y + Jxm * V x y ∧
      V (F x) (F y) ≤ Jmx * U x y + Jmm * V x y) :
    ∃! x, x ∈ s ∧ F x = x := by
  have hF : Set.MapsTo F s s := by
    intro x hx
    obtain ⟨hU, hV⟩ := hf x hx
    exact (hb (F x)).mpr ⟨hU.trans steady_box.1, hV.trans steady_box.2.1⟩
  exact two_block_fixed hs ⟨o, ho⟩ F hF U V hd
    (fun x hx y hy => (majorize_rows (hu x y) (hv x y) (hΔ x hx y hy)).1)
    (fun x hx y hy => (majorize_rows (hu x y) (hv x y) (hΔ x hx y hy)).2)

/-- Global increment bounds suffice for the iteration on a complete space. -/
theorem linear_iteration {A : Type} [MetricSpace A] [CompleteSpace A] [Nonempty A]
    (U V : A → A → ℝ) (F : A → A)
    (hd : ∀ x y, dist x y = max (50 * U x y) (V x y))
    (hu : ∀ x y, 0 ≤ U x y) (hv : ∀ x y, 0 ≤ V x y)
    (hΔ : ∀ x y, U (F x) (F y) ≤ Jxx * U x y + Jxm * V x y ∧
      V (F x) (F y) ≤ Jmx * U x y + Jmm * V x y) :
    ∃! x, F x = x := by
  exact two_block_affine F U V hd
    (fun x y => (majorize_rows (hu x y) (hv x y) (hΔ x y)).1)
    (fun x y => (majorize_rows (hu x y) (hv x y) (hΔ x y)).2)

/-- Convert the inner energy and exterior velocity estimates to the wake bounds. -/
theorem wake_of_iteration {l : ℝ} {u : Jet ℝ}
    (hi : ∀ i, MeasureTheory.MemLp (correctionGrad l u i) 2
        (dx.restrict {x | radius x < 1600}))
    (he : Real.sqrt (∫ x, sq (correctionGrad l u 0 x) + sq (correctionGrad l u 1 x)
         ∂(dx.restrict {x | radius x < 1600})) ≤ innerE)
    (ho : ∀ᵐ x ∂dx, 1600 < radius x → Real.sqrt (sq (correction l u x)) ≤ 0.35*0.00000087) :
    WakeBounds l u := by
  refine ⟨hi, he.trans_lt ?_, ho.mono ?_⟩
  · exact steady_box.2.2.1.trans_le (by norm_num)
  · intro x hx hr
    exact (hx hr).trans (by norm_num)

#print axioms steady_iteration
#print axioms linear_iteration
#print axioms wake_of_iteration

end Karman.Wake
