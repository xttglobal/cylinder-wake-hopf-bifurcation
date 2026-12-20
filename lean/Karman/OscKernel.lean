import Karman.PhysicalEnergy

namespace Karman.Wake

/-- When the coordinate and energy maps have the same kernel, a section gives
an injective energy representation and preserves the energy waveform. -/
theorem osc_kernel {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup U] [Module ℝ U]
    (A : X →ₗ[ℝ] U) (k : U →ₗ[ℝ] X) (M : X →L[ℝ] EnergySpace)
    (hk : ∀ u, A (k u) = u) (hm : ∀ x, A x = 0 → M x = 0) (hi : ∀ x, M x = 0 → A x = 0) :
    Function.Injective (M.toLinearMap.comp k) ∧ (∀ x, M (k (A x)) = M x) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    exact (hk u).symm.trans (hi (k u) hu)
  · intro x
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hm
    rw [map_sub, hk, sub_self]

#print axioms osc_kernel

end Karman.Wake
