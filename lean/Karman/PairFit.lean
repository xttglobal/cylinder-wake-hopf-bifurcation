import Karman.PairTrials
import Karman.TrialPoly

namespace Karman.Wake

open JetData

/-- The pair bounds need the six-term representation only on the closed unit disc. -/
theorem pair_fit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s t : ℂ) (hs : ‖s‖ ≤ 0.028) (h₀ : ‖(pairS : ℂ)‖ ≤ 0.028)
    (ht : ‖t‖ ≤ 0.00402) (hd : ‖s - (pairS : ℂ)‖ ≤ pairDelta)
    (k : ℕ) (v : ℕ → E) (U : ℂ → E) (W : E)
    (hv : ∀ j, j < 6 → ‖v j‖ ≤ pairCost k j)
    (hu : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, U z = ∑ j ∈ Finset.range 6, monoC s z j • v j)
    (hw : ‖(v 0 + (pairS : ℂ) • v 1 + (pairS : ℂ)^2 • v 3) - W‖ ≤ pairComp k)
    (htr : pairTr k < 0.000014)
    {b : ℝ} (hb : pairMove k < b) :
    ‖U t - U 0‖ ≤ 0.000014 ∧ ‖U t - W‖ < b := by
  have ht' : t ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ht.trans (by norm_num)
  rw [hu t ht', hu 0 (Metric.mem_closedBall_self zero_le_one)]
  refine pair_trials_lt s t hs h₀ ht hd k v
    (fun z => ∑ j ∈ Finset.range 6, monoC s z j • v j) W hv ?_ hw htr hb
  intro z
  simp [Finset.sum_range_succ, monoC, degree, smul_add, smul_smul, mul_comm z s]
  simp only [← add_assoc]
  rw [add_right_comm _ (z • v 2) (s ^ 2 • v 3)]

#print axioms pair_fit

end Karman.Wake
