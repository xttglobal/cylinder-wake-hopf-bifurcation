import Karman.JetPoly
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Grouping the jet pairing by bidegree -/

noncomputable section
namespace Karman.Wake.JetData

def cells := Finset.range 13 ×ˢ Finset.range 6

def bins := Finset.range 7 ×ˢ Finset.range 7

def binOf (i : ℕ × ℕ) := degree i.1 + degree i.2

def grouped (a : ℕ → ℕ → ℂ) (b : ℕ × ℕ) :=
  ∑ i ∈ cells.filter (fun i => binOf i = b), a i.1 i.2

/-- Collect the stress and trial products with the same powers of both variables. -/
theorem group_jets (s t : ℂ) (a : ℕ → ℕ → ℂ) :
    (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6, a i j * monoC s t i * monoC s t j) =
    ∑ b ∈ bins, grouped a b * s ^ b.1 * t ^ b.2 := by
  have hmap : ∀ i ∈ cells, binOf i ∈ bins := by decide +kernel
  calc
    _ = ∑ i ∈ cells, a i.1 i.2 * monoC s t i.1 * monoC s t i.2 := by
      rw [cells, Finset.sum_product]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [grouped, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← (Finset.mem_filter.mp hi).2]
      simp only [monoC, binOf, Prod.fst_add, Prod.snd_add, pow_add]
      ac_rfl

/-- The coefficient of the linear term in the second variable. -/
theorem group_lead (a : ℕ → ℕ → ℂ) :
    grouped a (0, 1) = a 0 2 + a 2 0 := by
  have h : cells.filter (fun i => binOf i = (0, 1)) = {(0, 2), (2, 0)} := by
    decide +kernel
  simp [grouped, h]

#print axioms group_jets
#print axioms group_lead

end Karman.Wake.JetData
