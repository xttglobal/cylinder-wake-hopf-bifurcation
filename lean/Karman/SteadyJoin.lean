import Karman.Iteration
import Karman.SteadyRows

/-! # Fixed points from the steady image and difference estimates -/

namespace Karman.Wake

open Box

/-- The steady map has a unique fixed point in the box, with bounded inner energy. -/
theorem steady_solve {A : Type} [MetricSpace A] (U V : A → A → ℝ) (o : A) (F : A → A)
    (hd : ∀ x y, dist x y = max (50 * U x y) (V x y))
    (hu : ∀ x y, 0 ≤ U x y) (hv : ∀ x y, 0 ≤ V x y)
    (s : Set A) (hs : IsComplete s) (ho : o ∈ s)
    (hb : ∀ x, x ∈ s ↔ U x o ≤ 0.0000000133 ∧ V x o ≤ 0.00000087)
    (e : A → ℝ)
    (hf : ∀ x ∈ s, ∃ p a b : ℝ,
      0 ≤ e x ∧ p ≤ (Box.P : ℝ) ∧ a ≤ (Box.A : ℝ) ∧
      e x ≤ (Box.X : ℝ) + (tP : ℝ) * p + (t0 : ℝ) * a ∧
      b ≤ (Ts : ℝ) * p + (Box.T0 : ℝ) * a + (rho : ℝ) + (H : ℝ) * (e x) ^ 2 ∧
      U (F x) o ≤ (bs : ℝ) * b ∧
      V (F x) o ≤ (C : ℝ) * ((D : ℝ) * b + (Box.D1 : ℝ) * p + (D0 : ℝ) * a +
        ((Box.q * Box.m) : ℝ) + ((DR * rhoW) : ℝ) + (Box.K : ℝ) * (e x) ^ 2))
    (hΔ : ∀ x ∈ s, ∀ y ∈ s, ∃ e b : ℝ,
      e ≤ U x y + (Box.e : ℝ) * V x y ∧
      b ≤ ((T + Box.T0 * C * Box.slope) : ℝ) * V x y + (Box.u : ℝ) * e ∧
      U (F x) (F y) ≤ (Box.b : ℝ) * b ∧
      V (F x) (F y) ≤ (C : ℝ) * ((D : ℝ) * b + ((Box.D1 + D0 * C * Box.slope) : ℝ) * V x y +
        2 * (Box.K : ℝ) * innerE * e)) :
    ∃! x, x ∈ s ∧ F x = x ∧ e x ≤ innerE := by
  have himage : ∀ x ∈ s, e x ≤ innerE ∧ U (F x) o ≤ boxX ∧ V (F x) o ≤ boxM := by
    intro x hx
    obtain ⟨p, a, b, he, hp, ha, he', hb', hU, hV⟩ := hf x hx
    exact image_rows he hp ha he' hb' hU hV
  have hrows : ∀ x ∈ s, ∀ y ∈ s, U (F x) (F y) ≤ Jxx * U x y + Jxm * V x y ∧
      V (F x) (F y) ≤ Jmx * U x y + Jmm * V x y := by
    intro x hx y hy
    obtain ⟨d, b, hd', hb', hU, hV⟩ := hΔ x hx y hy
    exact difference_rows hd' hb' hU hV
  obtain ⟨z, ⟨hz, hFz⟩, huniq⟩ := steady_iteration U V o F hd hu hv s hs ho hb
    (fun x hx => (himage x hx).2) hrows
  exact ⟨z, ⟨hz, hFz, (himage z hz).1⟩, fun y hy => huniq y ⟨hy.1, hy.2.1⟩⟩

/-- Global difference estimates give a unique fixed point on a complete space. -/
theorem linear_solve {A : Type} [MetricSpace A] [CompleteSpace A] [Nonempty A]
    (U V : A → A → ℝ) (F : A → A)
    (hd : ∀ x y, dist x y = max (50 * U x y) (V x y))
    (hu : ∀ x y, 0 ≤ U x y) (hv : ∀ x y, 0 ≤ V x y)
    (hΔ : ∀ x y, ∃ e b : ℝ,
      e ≤ U x y + (Box.e : ℝ) * V x y ∧
      b ≤ ((T + Box.T0 * C * Box.slope) : ℝ) * V x y + (Box.u : ℝ) * e ∧
      U (F x) (F y) ≤ (Box.b : ℝ) * b ∧
      V (F x) (F y) ≤ (C : ℝ) * ((D : ℝ) * b + ((Box.D1 + D0 * C * Box.slope) : ℝ) * V x y +
        2 * (Box.K : ℝ) * innerE * e)) :
    ∃! x, F x = x := by
  apply linear_iteration U V F hd hu hv
  intro x y
  obtain ⟨e, b, he, hb, hU, hV⟩ := hΔ x y
  exact difference_rows he hb hU hV

#print axioms steady_solve
#print axioms linear_solve

end Karman.Wake
