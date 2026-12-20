import Karman.ReducedJacobian

/-! The waveform derivative augmented by the length and frequency columns. -/

namespace Karman.Wake

/-- Projecting onto the first Fourier equation fixes both scalar increments.
The remaining equation in the kernel then fixes the normalized waveform. -/
theorem augmented_bijective {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (π : Y →L[ℝ] ℂ)
    (B : (ℝ × ℝ) →L[ℝ] Y) (m : ℂ) (hm : m.re ≠ 0)
    (hπ : ∀ x, π (T x) = 0) (hinj : Function.Injective T)
    (hsur : ∀ y, π y = 0 → ∃ x, T x = y)
    (hb : ∀ a b, π (B (a,b)) = -(a • m) + b • Complex.I) :
    Function.Bijective (fun z : X × (ℝ × ℝ) => T z.1 + B z.2) := by
  obtain ⟨e, he⟩ := jacobian_equiv m hm
  have hB (p : ℝ × ℝ) : π (B p) = e p := (hb p.1 p.2).trans (he p.1 p.2).symm
  constructor
  · rintro ⟨x,p⟩ ⟨x',p'⟩ h
    change T x + B p = T x' + B p' at h
    have hp := congrArg π h
    simp only [map_add, hπ, zero_add, hB] at hp
    obtain rfl := e.injective hp
    obtain rfl := hinj (add_right_cancel h)
    rfl
  · intro y
    obtain ⟨p, hp⟩ := e.surjective (π y)
    have hk : π (y - B p) = 0 := by rw [map_sub, hB, hp, sub_self]
    obtain ⟨x, hx⟩ := hsur _ hk
    exact ⟨(x,p), eq_sub_iff_add_eq.mp hx⟩

#print axioms augmented_bijective

end Karman.Wake
