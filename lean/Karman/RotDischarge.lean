import Karman.RotWire
import Karman.KernelClause

/-! # `rotated` (k = 12) for a steady branch, from the centre statement `rotCore`

`rotated_of_core` (RotWire.lean) at u := (b l).vel, with `Derivatives` and `Solenoidal` of the branch velocity read
off `SteadyBranch` as in `hker_of_branch`. This is Main's binder `rotated` (Main.lean l. 343–359, with the Im z band
as a premise since 19 Dec 19:00 UTC) for HS := `Freq.HSK`.
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Set VK Freq

theorem rot_discharge {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    {b : ℝ → Flow} (hB : SteadyBranch b) (z : ℝ → ℂ)
    (hs : ∀ l ∈ Ioo (23.4639607 : ℝ) 23.4639762, ∃ φ, SteadyCmp (correction l (b l).vel) φ)
    (hP : BaseChangeCertified) (hC : rotCore St) :
    ∀ l ∈ Ioo (23.4639607 : ℝ) 23.4639762, (z l).re = 0 →
      |LC / l * (z l).im - 8.5561| < 0.00251 →
    ∃ (V : Jet ℂ → HSK 12) (n : ℕ) (Λ : HSK 12 →L[ℂ] EuclideanSpace ℂ (Fin n))
        (P : HSK 12 →L[ℂ] St), (∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0) ∧
      (∃ C : ℝ, ∀ v, Z v → lpNorm v.u 2 dx ≤ C * ‖V v‖) ∧ (∀ v, ‖P v‖ ≤ ‖v‖) ∧
      (∀ v, Z v → ∃ r : ℝ, r ≤ 1.014*(LC*0.0000002*31)*‖V v‖^2 ∧
        ((8106479329266893/18014398509481984:ℝ) - rotGamma 12)*‖V v‖^2 ≤
          highForm l (b l).vel (z l) (rotDelta 12) 12 v + ‖Λ (V v)‖^2 + r) ∧
      (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
         (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
         (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
        (∀ x y w, inner ℂ x (Λ w) = inner ℂ (T x y) (P w)) ∧
        (∀ x y, ‖T x y‖^2 ≤
          ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
        (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper 12 true) (rotUpper 12 false)-e : ℝ) •
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)) := by
  intro l hl hz hν
  have hlI : l ∈ I := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hst := ((hB l hlI).2.2 1.1 (by norm_num [admissible])).2.1.self_of_nhds
  obtain ⟨φ, hφ⟩ := hs l hl
  exact rotated_of_core z hl hz hν hφ hP hst.1.1 hst.2.2.1 hC

end Karman.Wake

#print axioms Karman.Wake.rot_discharge
