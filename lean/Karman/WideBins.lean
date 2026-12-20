import Karman.UnitBins
import Karman.GroupJets

/-! # Direct pairing remainder on the unit bidisc -/

noncomputable section
namespace Karman.Wake
open JetData

def checkOther (fee : ℕ → ℕ → ℝ) :=
  ((∑ b ∈ bins.erase (0, 1), ‖grouped (pairing 0) b‖) +
    (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6, fee i j)) * 1.00000001 * 1.00000001

/-- Group the reference coefficients before taking norms, keeping every coefficient error. -/
theorem wide_bins (s t : ℂ) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (a : ℕ → ℕ → ℂ) (fee : ℕ → ℕ → ℝ)
    (he : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      ‖a i j - pairing 0 i j‖ ≤ fee i j * 1.00000001)
    (h : checkOther fee < 0.00000037) :
    ‖(∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6, a i j * monoC s t i * monoC s t j) -
      directLead * t‖ ≤ 0.00000037 := by
  have herr := unit_jets_error s t hs ht a (pairing 0) (fun i j => fee i j * 1.00000001) he
  simp only [← Finset.sum_mul] at herr
  have hb := unit_bins s t hs ht (grouped (pairing 0)) bins (by decide)
  have hl : grouped (pairing 0) (0, 1) = directLead := group_lead _
  rw [← group_jets, hl] at hb
  have hp : (1 : ℝ) ≤ 1.00000001 := by norm_num
  have hb' := hb.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hb) hp)
  have hsum := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add herr hb')
  rw [← add_mul, add_comm] at hsum
  exact (hsum.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hsum) hp)).trans h.le

#print axioms wide_bins

end Karman.Wake
