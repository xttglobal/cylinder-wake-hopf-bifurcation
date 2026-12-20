import Karman.WakeAngle
import Karman.GaussAngle
import Karman.GaussRadial
import Karman.AlgRadial
import Karman.AlgAngle
import Karman.GaussTotal

/-! # Cubic majorants for the part of W₁ outside the downstream chart

These are the three polar integrals in the corrected §15. The third includes
the reflected collar and only the part of the exterior with t ≤ 1600.
The Schur contribution d is kept separate.
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Real Set

def polarY (l r θ : ℝ) := √(l * (r - r * cos θ) / 2)

private theorem polar_sq {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (θ : ℝ) :
    polarY l r θ ^ 2 = l * (r - r * cos θ) / 2 :=
  sq_sqrt (div_nonneg (mul_nonneg hl.le
    (sub_nonneg.mpr (mul_le_of_le_one_right hr.le (cos_le_one θ)))) (by norm_num))

def algCube (l r θ : ℝ) :=
  if |θ| ≤ π then
    1 / ((1 + 2 * polarY l r θ ^ 2) * √(1 + 2 * polarY l r θ ^ 2)) / r ^ 2
  else 0

def outerCube (l r θ : ℝ) :=
  if |θ| ≤ π ∧ r * cos θ ≤ 1600 then exp (-3 * polarY l r θ ^ 2) / √r else 0

def collarCube (l r θ : ℝ) :=
  if |θ| ≤ π then exp (-3 * polarY l (3200 - r) θ ^ 2) / √(3200 - r) else 0

theorem omitted_gaussian {l : ℝ} (hl : 0 < l) :
    (∫ s in Ioi (0:ℝ), ∫ θ : ℝ, outerCube l (1600+s) θ) +
      (∫ r in Ioc (1599:ℝ) 1600, ∫ θ : ℝ, collarCube l r θ) ≤
    √(π ^ 3 / (1.5 * l)) * (4 / (3 * l * 1599)) + √(π ^ 3 / (3 * l)) / 1599 := by
  apply add_le_add
  · apply gauss_radial hl (T := 1600) (by norm_num)
    intro s hs
    have hr : 0 < 1600+s := add_pos (by norm_num) hs
    apply gauss_angle hl hr (polarY l (1600+s))
    intro θ
    unfold outerCube
    split
    · rename_i h
      right
      refine ⟨le_rfl, ?_⟩
      rw [polar_sq hl hr]
      refine ⟨wake_angle hl hr h.1, ?_⟩
      simpa only [add_sub_cancel_left] using wake_angle_down hl h.2
    · exact Or.inl rfl
  · apply gauss_collar hl
    intro r hr
    have hpos : 0 < 3200-r := sub_pos.mpr (hr.2.trans_lt (by norm_num))
    apply gauss_angle_full hl hpos (polarY l (3200-r))
    intro θ
    unfold collarCube
    split
    · rename_i h
      exact Or.inr ⟨le_rfl, (wake_angle hl hpos h).trans_eq (polar_sq hl hpos θ).symm⟩
    · exact Or.inl rfl

/-- The corrected estimate uses the extra reciprocal radius in the downstream term.
The four inputs are the three polar majorizations and the complementary Schur cost. -/
theorem omitted_mean {l a b c d : ℝ} (hl : 23.44 ≤ l)
    (ha : a^3 ≤ ∫ r in Ioi (1599:ℝ), 2*π/r^2)
    (hb : b^3 ≤ ∫ r in Ioi (1599:ℝ), ∫ θ : ℝ, algCube l r θ)
    (hc : c^3 ≤ (∫ s in Ioi (0:ℝ), ∫ θ : ℝ, outerCube l (1600+s) θ) +
      (∫ r in Ioc (1599:ℝ) 1600, ∫ θ : ℝ, collarCube l r θ))
    (hd : d ≤ 0.0021) :
    d + 0.26 * (0.230 * a + 3.42 * b + 1.94 * c) < 0.06903 := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have hh := alg_radial hp (fun r => 2*π/r^2) (fun r => ∫ θ : ℝ, algCube l r θ)
    (fun _ _ => le_rfl) (by
      intro r hr
      have hr' : 0 < r := lt_trans (by norm_num) hr
      apply alg_angle hp hr' _ (polarY l r)
      intro θ
      unfold algCube
      split
      · rename_i h
        exact Or.inr ⟨le_rfl, (wake_angle hp hr' h).trans_eq (polar_sq hp hr' θ).symm⟩
      · exact Or.inl rfl)
  exact gauss_total hl (ha.trans hh.1) (hb.trans hh.2) (hc.trans (omitted_gaussian hp)) hd

#print axioms omitted_gaussian
#print axioms omitted_mean
end Karman.Wake
