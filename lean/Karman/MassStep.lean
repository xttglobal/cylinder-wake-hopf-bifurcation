import Karman.GraphMass
import Karman.TestPressure
import Karman.LimitPressure
import Karman.Localization

/-! # The mass increment for higher harmonics -/

noncomputable section
namespace Karman.Wake
open MeasureTheory

/-- The rotated real part of the diagonal form at harmonic `k`. -/
def highForm (l : ℝ) (u : Jet ℝ) (z : ℂ) (δ : ℝ) (k : ℕ) (v : Jet ℂ) : ℝ :=
  ((1 - (δ : ℂ) * Complex.I) * ((LC / l : ℝ) : ℂ) *
    ((k : ℂ) * z * (massDiag v : ℂ) - formDiag l u v)).re

/-- Each harmonic above twelve adds the same nonnegative multiple of the mass.
The form vanishes on the kernel of the corresponding shifted operator. -/
theorem mass_step {l : ℝ} {u : Jet ℝ} {z : ℂ} {δ : ℝ} (hl : 0 < l)
    (hz : z.re = 0) (hi : 0 < z.im) (hd : 0 ≤ δ) :
    ∃ m : Jet ℂ → ℝ, (∀ v, 0 ≤ m v) ∧
      (∀ k : ℕ, 12 ≤ k → ∀ v, Z v → highForm l u z δ k v =
        highForm l u z δ 12 v + (k - 12 : ℝ) * m v) ∧
      (∀ k : ℕ, 12 ≤ k → ∀ v, Shifted l u (k * z) v 0 → highForm l u z δ k v = 0) := by
  refine ⟨fun v => δ * (LC / l) * z.im * massDiag v, ?_, ?_, ?_⟩
  · intro v
    have hLC : 0 < LC := by
      rw [LC, Rat.cast_pos]
      decide +kernel
    refine mul_nonneg (mul_nonneg (mul_nonneg hd (div_pos hLC hl).le) hi.le) ?_
    unfold massDiag
    exact integral_nonneg fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro k _ v _
    simp only [highForm, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im, hz]
    ring
  · intro k _ v hv
    have hdiag := graph_mass hv fun _ hp =>
      limit_pressure hv.2.1 hp fun _ hφ => test_pressure hφ hp
    rw [highForm, hdiag, sub_self, mul_zero, Complex.zero_re]

#print axioms mass_step

end Karman.Wake
