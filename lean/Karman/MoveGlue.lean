import Karman.TrialFields
import Karman.L4Bound
import Karman.MoveRoot

/-!
# The trial combinations of `move_pair` as test fields

The sw routes (`MoveSw0`, `MoveSw8`, `MoveSw2`) take trial fields as `TestSol`s. The pencil's U = A.U t and
Z = A.Z t̄ are combinations of `trialV` = `toVκ` of the stored stream fields, so they are `toVκ` of the same
combination of `TestSol`s.
-/

noncomputable section
namespace Karman.Wake
open JetData

/-- The archive's trial fields as `TestSol`s (zero off k < 2, j < 6). -/
def trialTS (A : TrialData.TrialArchive) (k j : ℕ) : VK.TestSol (rotKappa 1) :=
  if h : k < 2 ∧ j < 6 then
    streamField (trialPsi (A.coeff ⟨k, h.1⟩ ⟨j, h.2⟩)) (A.coeff ⟨k, h.1⟩ ⟨j, h.2⟩ 0)
      TrialStream.ξL (trial_streamHyp _) (rotKappa 1)
  else 0

theorem trialV_eq_TS (A : TrialData.TrialArchive) (k j : ℕ) :
    trialV A k j = VK.toVκ (rotKappa 1) (trialTS A k j) := by
  unfold trialV trialTS
  split_ifs
  · rfl
  · rw [← L4.incl_apply, map_zero]

/-- A trial combination with complex coefficients is `toVκ` of the same combination of test fields. -/
theorem trialComb_eq (A : TrialData.TrialArchive) (k : ℕ) (c : ℕ → ℂ) :
    ∑ j ∈ Finset.range 6, c j • trialV A k j =
      VK.toVκ (rotKappa 1) (∑ j ∈ Finset.range 6, c j • trialTS A k j) := by
  rw [← L4.incl_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, L4.incl_apply, trialV_eq_TS]

theorem trialPencil_U (A : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (l : ℝ) (t : ℂ) :
    (trialPencil A W l).U t = VK.toVκ (rotKappa 1)
      (∑ j ∈ Finset.range 6, monoC (((l : ℂ) - LC) / H0) t j • trialTS A 0 j) := by
  show VK.trialU (trialV A) (((l : ℂ) - LC) / H0) t = _
  exact trialComb_eq A 0 _

theorem trialPencil_Z (A : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (l : ℝ) (t : ℂ) :
    (trialPencil A W l).Z t = VK.toVκ (rotKappa 1)
      (∑ j ∈ Finset.range 6, monoC (star (((l : ℂ) - LC) / H0)) t j • trialTS A 1 j) := by
  show VK.trialZ (trialV A) (((l : ℂ) - LC) / H0) t = _
  exact trialComb_eq A 1 _

#print axioms trialPencil_U
#print axioms trialPencil_Z

end Karman.Wake
