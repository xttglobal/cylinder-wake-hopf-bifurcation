import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace Karman.Wake

/-- Combine the two incident row bounds for the velocity, then use the stress
and coupling estimates to control the energy. -/
theorem inc_energy (a b A B U V S R l v w W D H : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ A) (hb' : b ≤ B) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hvel : U^2 ≤ a^2 + b^2) (hh : V ≤ S / Real.sqrt 2 + l * Real.sqrt (v^2+w^2)*U)
    (hs : 0 ≤ S) (hl : 0 ≤ l) (hl' : l ≤ 23.49) (hs' : S ≤ R) (hw : Real.sqrt 2 ≤ W)
    (hd : Real.sqrt (v^2+w^2) ≤ D) (he : Real.sqrt (A^2+B^2) ≤ H)
    (hc : H < 2.5e-7) (hc' : R*W/2 + 23.49*D*2.5e-7 < 3.2e-7) :
    U < 2.5e-7 ∧ V < 3.2e-7 := by
  obtain ⟨hH, hsq⟩ := Real.sqrt_le_iff.mp he
  have hU : U < 2.5e-7 := by
    refine lt_of_le_of_lt ((sq_le_sq₀ hu hH).mp ?_) hc
    exact hvel.trans (le_trans (by gcongr) hsq)
  have hstress : S / Real.sqrt 2 = S * Real.sqrt 2 / 2 := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  have hR := hs.trans hs'
  have hD := (Real.sqrt_nonneg _).trans hd
  refine ⟨hU, lt_of_le_of_lt (hh.trans ?_) hc'⟩
  rw [hstress]
  gcongr

#print axioms inc_energy

end Karman.Wake
