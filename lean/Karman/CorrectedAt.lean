import Karman.DualOnto
import Karman.OrthoOnto
import Karman.PlaneVector
import Karman.ProjectedPrice
import Karman.SchurOrtho
import Karman.StreamPencil

namespace Karman.Wake

open ContinuousLinearMap (adjoint)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Subtracting a preimage of the projected residual gives a witness for
the defining conditions of the corrected trial. -/
theorem corrected_at [CompleteSpace E] (L : E →L[ℂ] E) (u z U : E) (hz : ‖z‖ = 1)
    (h : ∀ y, inner ℂ z y = 0 → ∃! x, inner ℂ u x = 0 ∧
      L x - inner ℂ z (L x) • z = y) :
    inner ℂ u (U - corrected L u z U) = 0 ∧ ∃ c : ℂ, L (corrected L u z U) = c • z := by
  have hy : inner ℂ z (L U - inner ℂ z (L U) • z) = 0 := by
    simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
  obtain ⟨x, hx, he⟩ := (h _ hy).exists
  have hex : ∃ v, inner ℂ u (U - v) = 0 ∧ ∃ c : ℂ, L v = c • z := by
    refine ⟨U - x, by rwa [sub_sub_cancel], inner ℂ z (L U) - inner ℂ z (L x), ?_⟩
    rw [map_sub, sub_smul, ← sub_eq_zero, sub_sub_sub_comm, he, sub_self]
  exact (Sector.canon_spec (Sector.exists_best hex)).1

/-- At a parameter satisfying the gap and index conditions, the two corrected
trials solve the complementary equations and their residuals control both errors. -/
theorem corrected_pair_at [CompleteSpace E] (A : StreamPencil E) (t : ℂ) (f : E →L[ℂ] ℂ)
    (hun : ‖A.u‖ = 1) (hzn : ‖A.z‖ = 1)
    (hu : ‖A.op t A.u‖ ≤ 0.0128) (hz : ‖adjoint (A.op t) A.z‖ ≤ 0.0054)
    (hg : ∀ x, f x = 0 → 0.090 * ‖x‖ ≤ ‖A.op t x‖)
    (hindex : ∀ K : E →L[ℂ] E, IsCompactOperator K →
      Function.Injective (A.op t + K) → Function.Surjective (A.op t + K)) :
    inner ℂ A.u (A.U t - A.primal t) = 0 ∧ (∃ c : ℂ, A.op t (A.primal t) = c • A.z) ∧
    inner ℂ A.z (A.Z (star t) - A.dual (star t)) = 0 ∧
    (∃ c : ℂ, adjoint (A.op t) (A.dual (star t)) = c • A.u) ∧
    0.088 * ‖A.U t - A.primal t‖ ≤ ‖A.op t (A.U t)‖ ∧
    0.088 * ‖A.Z (star t) - A.dual (star t)‖ ≤ ‖adjoint (A.op t) (A.Z (star t))‖ := by
  have hplane (v : E) (huv : inner ℂ A.u v = 0) (hv : ‖v‖ = 1) :=
    plane_vector (A.op t) f 0.090 hg A.u v hun hv huv
  have hinj := (schur_ortho (A.op t) A.u A.z hzn hu hz hplane).2
  have honto := ortho_onto (A.op t) A.u A.z hun hzn hinj hindex
  have hp := corrected_at (A.op t) A.u A.z (A.U t) hzn honto
  have hq := corrected_at (adjoint (A.op t)) A.z A.u (A.Z (star t)) hun
    (dual_onto (A.op t) A.u A.z hun hzn honto)
  have hdual : A.dual (star t) = corrected (adjoint (A.op t)) A.z A.u (A.Z (star t)) := by
    rw [StreamPencil.dual, StreamPencil.op, map_add, map_smulₛₗ, starRingEnd_apply]
  rw [← hdual] at hq
  refine ⟨hp.1, hp.2, hq.1, hq.2, projected_price (A.op t) A.u A.z (A.U t) (A.Z (star t))
    (A.primal t) (A.dual (star t)) hzn honto
    (schur_complement (A.op t) A.u A.z hzn hu hz hplane) hp.1 hp.2 hq.1 ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := hq.2
  rw [← (A.op t).adjoint_inner_left, hc, inner_smul_left, hx, mul_zero]

#print axioms corrected_at
#print axioms corrected_pair_at

end Karman.Wake
