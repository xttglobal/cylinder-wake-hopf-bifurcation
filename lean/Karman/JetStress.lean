import Karman.JetPoly
import Mathlib.Analysis.Complex.Basic

/-! # Norm estimates for the stress and trial jets and the flow remainder -/

namespace Karman.Wake.JetData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem norm_jet_le {s t : ℂ} {S D : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D)
    {n : ℕ} (a : ℕ → E) (b : ℕ → ℝ) (h : ∀ i ∈ Finset.range n, ‖a i‖ ≤ up * b i) :
    ‖∑ i ∈ Finset.range n, monoC s t i • a i‖ ≤
      ∑ i ∈ Finset.range n, b i * mon S D i * up := by
  apply norm_sum_le_of_le
  intro i hi
  have hm := norm_monoC_le hs ht i
  rw [norm_smul, mul_comm (b i), mul_assoc, mul_comm (b i) up]
  exact mul_le_mul hm (h i hi) (norm_nonneg _) ((norm_nonneg _).trans hm)

theorem stress_bound {s t : ℂ} {S D : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D) (k : ℕ)
    (a : ℕ → E) (h : ∀ i ∈ Finset.range 13, ‖a i‖ ≤ up * (rr k i + dr k i)) :
    ‖∑ i ∈ Finset.range 13, monoC s t i • a i‖ ≤ stress S D k :=
  norm_jet_le hs ht a (fun i => rr k i + dr k i) h

theorem trial_bound {s t : ℂ} {S D : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D) (k : ℕ)
    (a : ℕ → E) (h : ∀ i ∈ Finset.range 6, ‖a i‖ ≤ up * (vv k i + dv k i)) :
    ‖∑ i ∈ Finset.range 6, monoC s t i • a i‖ ≤ trial S D k :=
  norm_jet_le hs ht a (fun i => vv k i + dv k i) h

theorem jet_poly_flow {s t y : ℂ} {S D G : ℝ} (hs : ‖s‖ ≤ S) (ht : ‖t‖ ≤ D) (k : ℕ)
    (a : ℕ → ℕ → ℂ) (he : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖a i j - pairing k i j‖ ≤ allowance k i j)
    (hr : ‖y - (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
      a i j * monoC s t i * monoC s t j)‖ ≤ flow S D G) :
    ‖y - (pairing k 0 2 + pairing k 2 0) * t‖ ≤ poly S D k + flow S D G := by
  rw [add_comm (poly S D k)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hr (jet_poly hs ht k a he))

#print axioms stress_bound
#print axioms trial_bound
#print axioms jet_poly_flow

end Karman.Wake.JetData

