import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Dimension of the kernel in phase coordinates -/

namespace Karman.Wake

/-- The two phase coordinates identify the kernel with the real plane. -/
theorem phase_dimension {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (P Q : X →L[ℝ] ℝ) (v w : X)
    (hp : P v = 1) (hq : Q v = 0) (hp' : P w = 0) (hq' : Q w = 1)
    (hv : L v = 0) (hw : L w = 0)
    (hk : ∀ x, L x = 0 → ∃ a b : ℝ, x = a • v + b • w) :
    Module.finrank ℝ (LinearMap.ker L.toLinearMap) = 2 := by
  let f := (P.toLinearMap.prod Q.toLinearMap).domRestrict (LinearMap.ker L.toLinearMap)
  let g : ℝ × ℝ → LinearMap.ker L.toLinearMap := fun p =>
    ⟨p.1 • v + p.2 • w, by
      change L (p.1 • v + p.2 • w) = 0
      simp [hv, hw]⟩
  have hl : Function.LeftInverse g f := by
    intro x
    apply Subtype.ext
    change P x • v + Q x • w = (x : X)
    obtain ⟨a, b, hab⟩ := hk x x.property
    rw [hab]
    simp [smul_eq_mul, hp, hq, hp', hq']
  have hr : Function.RightInverse g f := by
    rintro ⟨a, b⟩
    change (P (a • v + b • w), Q (a • v + b • w)) = (a, b)
    simp [smul_eq_mul, hp, hq, hp', hq']
  let e := LinearEquiv.ofBijective f ⟨hl.injective, hr.surjective⟩
  rw [e.finrank_eq, Module.finrank_prod, CommSemiring.finrank_self]

#print axioms phase_dimension

end Karman.Wake
