import Karman.PhysicalEnergy

/-! # From the projected operator equation to a periodic wake -/

namespace Karman.Wake
open MeasureTheory

/-- For each time and test field the same linear functional evaluates the
projected residual at every frequency. Its continuity is unnecessary. -/
theorem projected_periodic {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q l w w₀ : ℝ}
    (T B : X →L[ℝ] F) (N : X →L[ℝ] X →L[ℝ] F) (x : X) (a : Oscillation)
    (u : Jet ℝ) (hw : 0 < w) (hm : X₀ q a.mean) (ha : Y a)
    (h : ∀ᵐ t ∂dτ, ∀ φ : Field ℝ, Test φ → ∃ P : F →ₗ[ℝ] ℝ, ∀ ω : ℝ,
      let v := perturb a t
      let R := fun y k => ω * a.dt t y k - lin l u v y k + l * conv v.u v y k
      (∫ y, (R y 0 * φ y 0 + R y 1 * φ y 1) ∂dx) =
        P (T x) + (ω - w₀) * P (B x) + l * P (N x x))
    (hn : waveform a ≠ 0) (he : T x + (w - w₀) • B x + l • N x x = 0) :
    Periodic q l w u a := by
  refine ⟨hw, hm, ha, ?_, ?_⟩
  · rw [physical_energy ha]
    exact div_pos (pow_pos (norm_pos_iff.mpr hn) 2) (mul_pos (by norm_num) Real.pi_pos)
  · filter_upwards [h] with t ht
    intro φ hφ
    obtain ⟨P, hP⟩ := ht φ hφ
    refine (hP w).trans ?_
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg P he

#print axioms projected_periodic

end Karman.Wake
