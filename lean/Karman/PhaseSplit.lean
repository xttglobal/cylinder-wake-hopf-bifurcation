import Mathlib.Analysis.Normed.Operator.Basic

/-! # Removing the two kernel directions by phase conditions -/

namespace Karman.Wake

/-- Restricting to the common kernel of the phase coordinates makes the
operator injective and preserves its range. -/
theorem phase_split {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y) (P Q : X →L[ℝ] ℝ) (ι : Z →L[ℝ] X)
    (v w : X) (hp : P v = 1) (hq : Q v = 0) (hp' : P w = 0) (hq' : Q w = 1)
    (hv : L v = 0) (hw : L w = 0)
    (hk : ∀ x, L x = 0 → ∃ a b : ℝ, x = a • v + b • w)
    (hι : Function.Injective ι) (hc : ∀ z, P (ι z) = 0 ∧ Q (ι z) = 0)
    (hr : ∀ x, P x = 0 → Q x = 0 → ∃ z, ι z = x) :
    Function.Injective (L.comp ι) ∧ (∀ x, ∃ z : Z, L (ι z) = L x) := by
  constructor
  · intro z z' h
    change L (ι z) = L (ι z') at h
    obtain ⟨a, b, hab⟩ := hk (ι z - ι z') (by rw [map_sub, h, sub_self])
    have ha : a = 0 := by
      simpa [smul_eq_mul, hp, hp', (hc z).1, (hc z').1] using congrArg P hab.symm
    have hb : b = 0 := by
      simpa [smul_eq_mul, hq, hq', (hc z).2, (hc z').2] using congrArg Q hab.symm
    apply hι
    exact sub_eq_zero.mp (by simpa [ha, hb] using hab)
  · intro x
    obtain ⟨z, hz⟩ := hr (x - P x • v - Q x • w)
      (by simp [smul_eq_mul, hp, hp']) (by simp [smul_eq_mul, hq, hq'])
    exact ⟨z, by simp [hz, hv, hw]⟩

#print axioms phase_split

end Karman.Wake
