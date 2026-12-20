import Karman.JetData
import Karman.JetRoot
import Karman.FineRoot

/-! # The two restrictions of the jet and the single adjoint correction -/

namespace Karman.Wake
open Set Metric

/-- Cancel the unknown leading coefficient before narrowing the trial disc.
Only the boxes touched by the two successive restrictions are required.
The input `hc` is the comparison in ../karmanhopf/tools/refine.py,
eleventh, recorded in ../karmanhopf/runs/final-assembly.log, line 192.
The inner radius lies in (0,1] by the domain assertion in tools/localize.py. -/
theorem restrict_jet {l : ℝ} {j : ℂ → ℂ} {A t : ℂ}
    (hl : l ∈ Icc (23.463916 : ℝ) 23.464021)
    (ha : 0 < ‖A‖) (ht : ‖t‖ < 0.068) (hz : j t = 0)
    (hc : jetRatio 0.106 0.068 ∈ Ioc 0 1 ∧ jetRatio 0.031 (jetRatio 0.106 0.068) < 0.00402)
    (hp : ∀ S ∈ Ioc (0:ℝ) 0.6251, ∀ D ∈ Ioc (0:ℝ) 1, |scaled l| ≤ S → ‖t‖ ≤ D →
        ‖j t - A*t‖ ≤ jetRatio S D * ‖A‖) :
    ‖t‖ < 0.00402 := by
  have hs := scaled_on_inner hl
  have h (S : ℝ) (hS : S ∈ Ioc (0:ℝ) 0.6251) (D : ℝ) (hD : D ∈ Ioc (0:ℝ) 1)
      (hL : 0.028 ≤ S) (hT : ‖t‖ ≤ D) : ‖t‖ ≤ jetRatio S D := by
    have b := hp S hS D hD (hs.le.trans hL) hT
    rw [hz, zero_sub, norm_neg, norm_mul, mul_comm ‖A‖] at b
    exact (mul_le_mul_iff_left₀ ha).mp b
  exact (h 0.031 (by norm_num) _ hc.1 (by norm_num)
    (h 0.106 (by norm_num) 0.068 (by norm_num) (by norm_num) ht.le)).trans_lt hc.2

/-- Restrict the residual and pair it with a left null vector. The comparison
`hc` is ../karmanhopf/tools/tight.py, crossing, recorded in
../karmanhopf/runs/final-tight.log, line 1. -/
theorem correct_jet {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {l : ℝ} {A t : ℂ} (hl : l ∈ Ioo 23.463916 23.464021) (ha : 0 < ‖A‖)
    (ht : ‖t‖ < 0.00402)
    (hc : correctedRatio 0.028 0.00402 < 0.000597)
    (hp : |scaled l| < 0.028 → ‖t‖ < 0.00402 →
        ∃ LU Z Zs z : E, inner ℂ z LU = 0 ∧ ‖Z - Zs‖ < 0.00004018 ∧
          ‖z - Zs‖ < 0.00003437 ∧
          ‖inner ℂ Z LU - A*t‖ + ‖LU‖ * (0.00004018 + 0.00003437) ≤
            correctedRatio 0.028 0.00402 * ‖A‖) :
    ‖t‖ < 0.000597 := by
  obtain ⟨LU,Z,Zs,z,hz,hZ,hadj,he⟩ := hp (scaled_on_inner (Ioo_subset_Icc_self hl)) ht
  exact fine_root LU Z Zs z A t ha hz hZ hadj (he.trans_lt (mul_lt_mul_of_pos_right hc ha))

#print axioms restrict_jet
#print axioms correct_jet
end Karman.Wake
