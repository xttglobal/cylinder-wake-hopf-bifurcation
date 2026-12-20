import Karman.Statement
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Ring

/-! # Testing the homogeneous shifted graph against its velocity -/

noncomputable section
namespace Karman.Wake
open MeasureTheory

def formDiag (l : ℝ) (u : Jet ℝ) (v : Jet ℂ) : ℂ :=
  ∫ x, star (v.u x 0) * lin l u v x 0 + star (v.u x 1) * lin l u v x 1 ∂dx

def massDiag (v : Jet ℂ) : ℝ :=
  ∫ x, ‖v.u x 0‖ ^ 2 + ‖v.u x 1‖ ^ 2 ∂dx

private theorem star_mul_self_mass (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- When the velocity annihilates pressure gradients, its diagonal form is the
spectral parameter times its squared L² mass. -/
theorem graph_mass {l : ℝ} {u : Jet ℝ} {z : ℂ} {v : Jet ℂ} (h : Shifted l u z v 0)
    (hp : ∀ p : Pressure ℂ, D1 2 p →
      (∫ x, star (v.u x 0) * p.grad x 0 + star (v.u x 1) * p.grad x 1 ∂dx) = 0) :
    formDiag l u v = z * (massDiag v : ℂ) := by
  obtain ⟨_, ⟨hv, _⟩, _, p, hD, heq⟩ := h
  have hgrad : MemLp p.grad 2 dx := by simpa only [ENNReal.ofReal_ofNat] using hD.2
  have htest (w : Field ℂ) (hw : MemLp w 2 dx) :
      Integrable (fun x => star (v.u x 0) * w x 0 + star (v.u x 1) * w x 1) dx := by
    exact ((hv.eval 0).star.integrable_mul (hw.eval 0)).add
      ((hv.eval 1).star.integrable_mul (hw.eval 1))
  have hm : Integrable (fun x => ((‖v.u x 0‖ ^ 2 + ‖v.u x 1‖ ^ 2 : ℝ) : ℂ)) dx := by
    simp only [Complex.ofReal_add, ← star_mul_self_mass]
    exact htest v.u hv
  calc
    formDiag l u v = ∫ x, z * ((‖v.u x 0‖ ^ 2 + ‖v.u x 1‖ ^ 2 : ℝ) : ℂ) +
        (star (v.u x 0) * p.grad x 0 + star (v.u x 1) * p.grad x 1) ∂dx := by
      apply integral_congr_ae
      filter_upwards [heq] with x hx
      have hlin (k : Idx) : lin l u v x k = p.grad x k + z * v.u x k := by
        simpa only [Pi.zero_apply, zero_add] using sub_eq_iff_eq_add.mp (hx k)
      simp only [hlin, Complex.ofReal_add, ← star_mul_self_mass]
      ring
    _ = z * (massDiag v : ℂ) := by
      rw [integral_add (hm.const_mul z) (htest p.grad hgrad), hp p hD, add_zero,
        integral_const_mul, integral_complex_ofReal, massDiag]

#print axioms graph_mass

end Karman.Wake
