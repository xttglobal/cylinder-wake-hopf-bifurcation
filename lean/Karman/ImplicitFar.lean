import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Contracting

namespace Karman.Wake

/-- The implicit far equation has a unique solution in the closed ball when
the forcing fits in the margin left by the contraction. -/
theorem implicit_far {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (G : E → E) (R : E) (M q : ℝ) (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq : q < 1) (hz : G 0 = 0)
    (hLip : ∀ x, ‖x‖ ≤ M → ∀ y, ‖y‖ ≤ M → ‖G x - G y‖ ≤ q * ‖x - y‖)
    (hR : ‖R‖ ≤ (1 - q) * M) : ∃! x, ‖x‖ ≤ M ∧ R + G x = x := by
  let s := Metric.closedBall (0 : E) M
  let F := fun x => R + G x
  have hF : Set.MapsTo F s s := by
    intro x hx
    have hxm : ‖x‖ ≤ M := mem_closedBall_zero_iff.mp hx
    have hg := hLip x hxm 0 (by simpa only [norm_zero] using hM)
    rw [hz, sub_zero, sub_zero] at hg
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖R + G x‖ ≤ ‖R‖ + ‖G x‖ := norm_add_le _ _
      _ ≤ (1 - q) * M + q * M :=
        add_le_add hR (hg.trans (mul_le_mul_of_nonneg_left hxm hq0))
      _ = M := by rw [sub_mul, one_mul, sub_add_cancel]
  let T := hF.restrict F s s
  have hc : ContractingWith ⟨q, hq0⟩ T := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (R + G x) (R + G y) ≤ q * dist (x : E) (y : E)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
    exact hLip x (mem_closedBall_zero_iff.mp x.property) y (mem_closedBall_zero_iff.mp y.property)
  have hs : IsComplete s := Metric.isClosed_closedBall.isComplete
  letI := hs.completeSpace_coe
  letI : Nonempty s := ⟨⟨0, Metric.mem_closedBall_self hM⟩⟩
  let x := ContractingWith.fixedPoint T hc
  refine ⟨x, ⟨mem_closedBall_zero_iff.mp x.property, congrArg Subtype.val hc.fixedPoint_isFixedPt⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  let z : s := ⟨y, mem_closedBall_zero_iff.mpr hy⟩
  have htz : T z = z := Subtype.ext hfy
  exact congrArg Subtype.val (hc.fixedPoint_unique htz)

/-- At a maximizing row the weighted contraction margin controls the full
difference by that row's weighted forcing. -/
theorem far_rows {β q d r : Fin 5 → ℝ} {C D : ℝ} (hC : 0 < C) (hd : ∀ i, d i ≤ D)
    (hatt : ∃ i, d i = D) (hb : ∀ i, 0 < β i) (hs : ∀ i, 1 / C ≤ β i * (1 - q i))
    (hD : 0 ≤ D) (hl : ∀ i, d i ≤ r i + q i * D) : ∃ i, D ≤ C * (β i * r i) := by
  have hmax : IsGreatest (Set.range d) D := by
    refine ⟨hatt, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hd i
  obtain ⟨i, hi⟩ := hmax.1
  have hr : (1 - q i) * D ≤ r i := by
    rw [sub_mul, one_mul, sub_le_iff_le_add]
    exact hi.ge.trans (hl i)
  refine ⟨i, ?_⟩
  rw [mul_comm C, ← div_le_iff₀ hC]
  calc
    D / C = 1 / C * D := by rw [div_mul_eq_mul_div, one_mul]
    _ ≤ β i * (1 - q i) * D := mul_le_mul_of_nonneg_right (hs i) hD
    _ ≤ β i * r i := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr (hb i).le

#print axioms implicit_far
#print axioms far_rows

end Karman.Wake
