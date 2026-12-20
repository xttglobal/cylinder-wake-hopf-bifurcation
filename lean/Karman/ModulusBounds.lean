import Karman.JetData

/-! Rational brackets for `JetData.modulus` (the upward-rounded complex norm of pairing.py), so that
comparisons through `poly` can be evaluated by `norm_num` once each modulus is replaced by a
rational upper bound whose square dominates re² + im². -/

namespace Karman.Wake
open JetData

theorem norm_le_of_sq {w : ℂ} {q : ℝ} (hq : 0 ≤ q) (h : w.re ^ 2 + w.im ^ 2 ≤ q ^ 2) : ‖w‖ ≤ q := by
  rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
  exact Real.sqrt_le_iff.mpr ⟨hq, h⟩

theorem modulus_le_of {w : ℂ} {q : ℝ} (hq : 0 ≤ q) (h : w.re ^ 2 + w.im ^ 2 ≤ q ^ 2) :
    modulus w ≤ (10 ^ 20 * q + 1) / 10 ^ 20 := by
  unfold modulus
  gcongr
  exact (Int.floor_le _).trans (by gcongr; exact norm_le_of_sq hq h)

theorem modulus_pos (w : ℂ) : 0 < modulus w := by
  unfold modulus
  have : (0 : ℝ) ≤ ⌊10 ^ 20 * ‖w‖⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  positivity

#print axioms modulus_le_of
#print axioms modulus_pos

end Karman.Wake
