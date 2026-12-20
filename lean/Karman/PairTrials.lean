import Karman.PairData
import Karman.TrialShift

namespace Karman.Wake

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s t : ℂ) (hs : ‖s‖ ≤ 0.028) (h₀ : ‖(pairS : ℂ)‖ ≤ 0.028)
    (ht : ‖t‖ ≤ 0.00402) (hd : ‖s - (pairS : ℂ)‖ ≤ pairDelta)
    (k : ℕ) (v : ℕ → E) (U : ℂ → E) (W : E)
    (hv : ∀ j, j < 6 → ‖v j‖ ≤ pairCost k j)
    (hu : ∀ z : ℂ, U z = v 0 + s • v 1 + s^2 • v 3 + z • (v 2 + s • v 4) + z^2 • v 5)
    (hw : ‖(v 0 + (pairS : ℂ) • v 1 + (pairS : ℂ)^2 • v 3) - W‖ ≤ pairComp k)
    (htr : pairTr k < 0.000014)

include hs h₀ ht hd hv hu hw htr

/-- Control both the change along the trial and the distance to its compressed reference. -/
theorem pair_trials :
    ‖U t - U 0‖ ≤ 0.000014 ∧ ‖U t - W‖ ≤ pairMove k := by
  have hzero : U 0 = v 0 + s • v 1 + s^2 • v 3 := by simpa using hu 0
  rw [hu t, hzero]
  have h := trial_shift v (pairCost k) W s pairS t 0.028 0.00402 pairDelta (pairComp k)
    hv hs h₀ ht hd hw
  exact ⟨h.1.trans htr.le, h.2⟩

theorem pair_trials_lt {b : ℝ} (hb : pairMove k < b) :
    ‖U t - U 0‖ ≤ 0.000014 ∧ ‖U t - W‖ < b := by
  have h := pair_trials s t hs h₀ ht hd k v U W hv hu hw htr
  exact ⟨h.1, h.2.trans_lt hb⟩

#print axioms pair_trials
#print axioms pair_trials_lt

end Karman.Wake
