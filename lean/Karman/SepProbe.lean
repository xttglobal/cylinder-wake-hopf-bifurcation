import Karman.Statement
import Mathlib.Analysis.LocallyConvex.SeparatingDual

namespace Karman.Wake
open MeasureTheory

/-- Tensor tests separate the source when their finite sums span a norm-dense
subspace of the continuous dual. -/
theorem sep_probe {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ℝ → Field ℝ → F →ₗ[ℝ] ℝ)
    (data : ∃ S : Set (F →L[ℝ] ℝ),
      Dense (Submodule.span ℝ S : Set (F →L[ℝ] ℝ)) ∧
      ∀ p ∈ S, ∃ (s : Finset ℕ) (φ : ℕ → Field ℝ) (f : ℕ → ℝ → ℝ),
        (∀ i ∈ s, Test (φ i)) ∧
        ∀ x, p x = ∑ i ∈ s, ∫ t, f i t * P t (φ i) x ∂dτ) :
    ∀ v, (∀ᵐ t ∂dτ, ∀ φ, Test φ → P t φ v = 0) → v = 0 := by
  obtain ⟨S, hd, hS⟩ := data
  intro v hv
  have heval : ContinuousLinearMap.apply ℝ ℝ v = 0 := by
    apply ContinuousLinearMap.ext_on hd
    intro p hp
    change p v = 0
    obtain ⟨s, φ, f, hφ, h⟩ := hS p hp
    rw [h v]
    refine Finset.sum_eq_zero fun i hi => integral_eq_zero_of_ae ?_
    filter_upwards [hv] with t ht
    simp [ht (φ i) (hφ i hi)]
  exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    fun p => DFunLike.congr_fun heval p

#print axioms sep_probe

end Karman.Wake
