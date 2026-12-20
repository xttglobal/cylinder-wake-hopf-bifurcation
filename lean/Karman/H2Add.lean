import Karman.TestLinear
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

namespace Karman.Wake
open MeasureTheory

/-- The L² closure of the real test fields is closed under addition. -/
theorem h2_add_real {a b : Field ℝ} (ha : H₂ a) (hb : H₂ b) : H₂ (a + b) := by
  refine ⟨ha.1.add hb.1, fun ε hε => ?_⟩
  obtain ⟨φ, hφ, h₁⟩ := ha.2 (ε / 2) (half_pos hε)
  obtain ⟨ψ, hψ, h₂⟩ := hb.2 (ε / 2) (half_pos hε)
  refine ⟨φ + ψ, test_add_real hφ hψ, ?_⟩
  have hm : MemLp φ 2 dx := by
    unfold dx
    exact hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  rw [add_sub_add_comm]
  calc
    lpNorm (a - φ + (b - ψ)) 2 dx ≤ lpNorm (a - φ) 2 dx + lpNorm (b - ψ) 2 dx :=
      lpNorm_add_le (ha.1.sub hm) one_le_two
    _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
    _ = ε := add_halves ε

#print axioms h2_add_real

end Karman.Wake
