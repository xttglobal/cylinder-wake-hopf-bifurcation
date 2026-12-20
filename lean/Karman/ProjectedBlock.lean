import Karman.DualTest
import Karman.OrthoOnto
import Karman.PlaneVector
import Karman.SchurOrtho
import Karman.TrialProjection

namespace Karman.Wake

open ContinuousLinearMap (adjoint)
open Filter
open scoped Topology

/-- The gap on a hyperplane and the index hypothesis give the Schur block
conditions for the corrected right trial and the conjugated adjoint test. -/
theorem projected_block {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L M : E →L[ℂ] E) (u z : E) (U Z P Q : ℂ → E)
    (f : E →L[ℂ] ℂ) (r s : ℂ)
    (hun : ‖u‖ = 1) (hzn : ‖z‖ = 1)
    (hu : ‖L u‖ ≤ 0.0128) (hz : ‖adjoint L z‖ ≤ 0.0054)
    (hg : ∀ x, f x = 0 → 0.090 * ‖x‖ ≤ ‖L x‖)
    (hindex : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (L + K) → Function.Surjective (L + K))
    (hU : AnalyticAt ℂ U 0) (hZ : AnalyticAt ℂ Z 0)
    (hru : ‖U 0 - r • u‖ < ‖r • u‖) (hsz : ‖Z 0 - s • z‖ < ‖s • z‖)
    (hp : ∀ᶠ t in 𝓝 (0 : ℂ), inner ℂ u (U t - P t) = 0 ∧
      ∃ c : ℂ, (L + t • M) (P t) = c • z)
    (hq : ∀ᶠ t in 𝓝 (0 : ℂ), inner ℂ z (Z t - Q t) = 0 ∧
      ∃ c : ℂ, (adjoint L + t • adjoint M) (Q t) = c • u) :
    inner ℂ u (P 0) ≠ 0 ∧
    (∀ x, inner ℂ u x = 0 → L x = 0 → x = 0) ∧
    DifferentiableAt ℂ P 0 ∧
    DifferentiableAt ℂ (fun t => innerSL ℂ (Q (star t))) 0 ∧
    (∀ x, inner ℂ u x = 0 → inner ℂ (Q 0) (L x) = 0) ∧
    inner ℂ (Q 0) z ≠ 0 ∧ (∃ c : ℂ, L (P 0) = c • z) := by
  obtain ⟨hker, hinj⟩ := schur_ortho L u z hzn hu hz
    (fun v huv hv => plane_vector L f 0.090 hg u v hun hv huv)
  have honto := ortho_onto L u z hun hzn hinj hindex
  have hP := ortho_analytic L M u z U P hU hzn honto hp
  obtain ⟨hQ, hann, hzq⟩ := dual_test L M u z Z Q hZ hun hzn honto hq
  obtain ⟨hup, c, hc⟩ := hp.self_of_nhds
  rw [zero_smul, add_zero] at hc
  have htrial (v V W : E) (a : ℂ) (ha : ‖V - a • v‖ < ‖a • v‖)
      (hv : inner ℂ v (V - W) = 0) : inner ℂ v W ≠ 0 := by
    intro h
    apply trial_projection (a • v) V (V - W) ha (by rw [inner_smul_left, hv, mul_zero])
    rw [sub_sub_cancel, inner_smul_left, h, mul_zero]
  exact ⟨htrial u _ _ r hru hup, hker, hP.differentiableAt, hQ, hann,
    fun h => htrial z _ _ s hsz hzq (inner_eq_zero_symm.mp h), c, hc⟩

#print axioms projected_block

end Karman.Wake
