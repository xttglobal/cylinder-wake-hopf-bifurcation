import Karman.SteadyLinear

/-! # Symmetry and wake bounds for the steady fixed point -/

namespace Karman.Wake

open Box MeasureTheory

/-- The unique steady fixed point is reflection invariant and its jet satisfies the wake bounds. -/
theorem wake_fixed {l : ℝ} {A : Type} [MetricSpace A] (U V : A → A → ℝ) (o : A) (F : A → A)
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
        2 * (Box.K : ℝ) * innerE * e))
    (R : A → A) (v : A → Jet ℝ) (hsym : ∀ x ∈ s, R x ∈ s)
    (hcomm : ∀ x ∈ s, R (F x) = F (R x)) (href : ∀ x ∈ s, R x = x → Symmetric (v x))
    (hi : ∀ x ∈ s, F x = x → ∀ i, MemLp (correctionGrad l (v x) i) 2
        (dx.restrict {x | radius x < 1600}))
    (he : ∀ x ∈ s, F x = x → Real.sqrt (∫ y, sq (correctionGrad l (v x) 0 y) +
        sq (correctionGrad l (v x) 1 y) ∂(dx.restrict {y | radius y < 1600})) ≤ e x)
    (ho' : ∀ x ∈ s, F x = x → ∀ᵐ y ∂dx, 1600 < radius y →
        Real.sqrt (sq (correction l (v x) y)) ≤ 0.35 * V x o) :
    ∃ x ∈ s, F x = x ∧ Symmetric (v x) ∧ WakeBounds l (v x) := by
  obtain ⟨x, ⟨hx, hFx, hE⟩, huniq⟩ := steady_solve U V o F hd hu hv s hs ho hb e hf hΔ
  have hfixed : ∃! y, y ∈ s ∧ F y = y := by
    refine ⟨x, ⟨hx, hFx⟩, ?_⟩
    rintro y ⟨hy, hFy⟩
    obtain ⟨p, a, b, he₀, hp, ha, he', hb', hU, hV⟩ := hf y hy
    exact huniq y ⟨hy, hFy, (image_rows he₀ hp ha he' hb' hU hV).1⟩
  have hRx := symmetric_fixed F R hfixed (fun _ hy => hsym _ hy)
    (fun y hy => (hcomm y hy).symm) hx hFx
  refine ⟨x, hx, hFx, href x hx hRx, wake_of_iteration (hi x hx hFx)
    ((he x hx hFx).trans hE) ((ho' x hx hFx).mono ?_)⟩
  intro y hy hr
  exact (hy hr).trans (mul_le_mul_of_nonneg_left ((hb x).mp hx).2 (by norm_num))

#print axioms wake_fixed

end Karman.Wake
