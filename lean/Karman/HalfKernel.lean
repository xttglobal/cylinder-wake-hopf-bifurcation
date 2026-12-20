import Karman.HalfEquiv

/-! Half-period symmetry removes the kernel ambiguity in the cubic projection. -/

namespace Karman.Wake

/-- Injectivity on the correction space forces every kernel vector to be odd.
Polarizing the projected quadratic term then gives zero against the odd mode. -/
theorem half_kernel {X F Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : X →L[ℝ] F) (N : X →L[ℝ] X →L[ℝ] F) (π : F →L[ℝ] ℂ) (v : X)
    (ι : Z →L[ℝ] X) (hinj : Function.Injective (T.comp ι))
    (S : X →L[ℝ] X) (U : F →L[ℝ] F) (hs : S v = -v) (hi : ∀ x, ∃ z, x + S x = ι z)
    (ht : ∀ y, U (T y) = T (S y)) (hn : ∀ y, U (N y y) = N (S y) (S y))
    (hφ : ∀ y, π (U y) = -π y) :
    ∀ r : X, T r = 0 → π (N r v + N v r) = 0 := by
  intro r hr
  obtain ⟨z, hz⟩ := hi r
  have hz0 : z = 0 := by
    apply hinj
    change T (ι z) = T (ι 0)
    rw [← hz, map_add, ← ht, hr, map_zero, zero_add, map_zero, map_zero]
  have hsr : S r = -r := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, hz, hz0, map_zero]
  have hsv : S (r + v) = -(r + v) := by rw [map_add, hsr, hs, neg_add]
  have hr0 := half_zero N r S U π hsr hn hφ
  have hv0 := half_zero N v S U π hs hn hφ
  rw [add_comm]
  simpa only [map_add, add_apply, hr0, hv0, zero_add, add_zero]
    using half_zero N (r + v) S U π hsv hn hφ

#print axioms half_kernel

end Karman.Wake
