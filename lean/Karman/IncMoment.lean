import Karman.IncInput
import Karman.FourierPlane
import Karman.Statement

namespace Karman.Wake

open MeasureTheory Incident

/-- Bound the incident sources using the moments of the increment and the
weighted planar energy of its Fourier amplitude. -/
theorem inc_moment (a : Point → ℝ) (Y : ℂ → ℝ) (l p q s r f z w J v : ℝ)
    (hv : 0 ≤ v) (hv' : v ≤ 0.00003467)
    (ha : ∀ᵐ t ∂dx, 0 ≤ a t)
    (hA : Integrable (fun t => a t ^ 2) dx) (hB : Integrable (fun t => a t ^ 4) dx)
    (hD : ∀ᵐ z ∂volume, 0 ≤ Y z)
    (hI : Integrable (fun z => (‖z‖^2+0.186^2) * Y z ^ 2))
    (hV : (∫ z, (‖z‖^2+0.186^2) * Y z ^ 2) ≤ v^2)
    (hF : J^4 = (∫ z, (Y z) ^ (4 / 3 : ℝ)) ^ 3)
    (hl : 0 ≤ l) (hl' : l ≤ 23.49)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z) (hw : 0 ≤ w) (hf : 0 ≤ f)
    (hs : s ≤ l/Real.sqrt 2 * (p*z+w/2)) (hr : r ≤ l/Real.sqrt 2 * (q*f+f^2/2))
    (hJ : 0 ≤ J) (hY : f^2 ≤ 1 / (2*Real.pi) * J^2)
    (hd' : (∫ t, a t ^ 2 ∂dx) ≤ (v/0.186)^2) (hf' : (∫ t, a t ^ 4 ∂dx) ≤ f^4)
    (hz' : z^6 = (∫ t, a t ^ 3 ∂dx)^2) (hw' : w^6 = (∫ t, a t ^ (12/5:ℝ) ∂dx)^5)
    (h₁ : incD*incD4^2 ≤ 0.000071^3) (h₂ : incD^4*incD4^2 ≤ (1.32e-8)^3) :
    s ≤ incS1 p ∧ r ≤ incS2 q := by
  have hH := fourier_plane Y 0.186 0.00003467 J (by positivity) hD hI
    (hV.trans (pow_le_pow_left₀ hv hv' 2)) hF
  have hd : v / 0.186 ≤ incD := div_le_div_of_nonneg_right hv' (by positivity)
  refine inc_input dx (fun t => a t ^ 2) (fun t => a t ^ 4)
    (fun t => a t ^ (12 / 5 : ℝ)) (fun t => a t ^ 3) f z w
    ?_ ?_ ?_ ?_ ?_ ?_ hA hB l p q s r J hl hl' hp hq hz hw hf hs hr hJ hY hH
    (hd'.trans (pow_le_pow_left₀ (by positivity) hd 2)) hf' hz' hw' h₁ h₂
  · exact Filter.Eventually.of_forall fun t => sq_nonneg _
  · exact ha.mono fun t ht => pow_nonneg ht 4
  · exact ha.mono fun t ht => Real.rpow_nonneg ht _
  · exact ha.mono fun t ht => pow_nonneg ht 3
  · filter_upwards [ha] with t ht
    rw [← Real.rpow_mul_natCast ht, show (12 / 5 : ℝ) * ↑(5 : ℕ) = ↑(12 : ℕ) by norm_num,
      Real.rpow_natCast]
    ring
  · exact Filter.Eventually.of_forall fun t => by ring

#print axioms inc_moment

end Karman.Wake
