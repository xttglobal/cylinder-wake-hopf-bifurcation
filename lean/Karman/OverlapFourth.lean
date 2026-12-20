import Karman.Statement
import Karman.RoundRoot

/-! # Fourth norm of a pair of velocity components -/

noncomputable section
namespace Karman.Wake
open MeasureTheory

def density (a b : Point → ℂ) (t : Point) : ℝ := ‖a t‖^2 + ‖b t‖^2

def fourthNorm (a b : Point → ℂ) := Real.sqrt (Real.sqrt (∫ t, density a b t ^ 2 ∂dx))

theorem overlap_fourth (a b : Point → ℂ) (ha : MemLp a 4 dx) (hb : MemLp b 4 dx) :
    0 ≤ fourthNorm a b ∧ MemLp (density a b) 2 dx ∧
    (∫ t, density a b t ^ 2 ∂dx) ≤ fourthNorm a b ^ 4 := by
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · have hdiv : (4 : ENNReal) / 2 = 2 := by
      rw [show (4 : ENNReal) = 2 * 2 by norm_num,
        ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    have hs (f : Point → ℂ) (hf : MemLp f 4 dx) : MemLp (fun t => ‖f t‖^2) 2 dx := by
      simpa only [hdiv, ENNReal.toReal_ofNat, Real.rpow_two] using hf.norm_rpow_div 2
    exact (hs a ha).add (hs b hb)
  · have hn : 0 ≤ ∫ t, density a b t ^ 2 ∂dx := integral_nonneg fun _ => sq_nonneg _
    rw [fourthNorm, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hn]

theorem overlap_root (a b : Point → ℂ) (u : ℝ)
    (hu : Real.sqrt (∫ t, density a b t ^ 2 ∂dx) ≤ u) :
    fourthNorm a b ≤ roundRoot u :=
  (Real.sqrt_le_sqrt hu).trans (sqrt_roundRoot u)

#print axioms overlap_fourth
#print axioms overlap_root

end Karman.Wake
