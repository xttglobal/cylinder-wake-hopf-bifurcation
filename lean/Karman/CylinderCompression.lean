import Karman.CompactEnergy
import Karman.CompactNano
import Karman.CompFit
import Karman.BinderType

/-! # The compact trial and the six coefficient comparisons -/

namespace Karman.Wake

/-- The two numerical tests in `oscillation/tools/portable.py`, lines 87,
120–139 and 148, are the strict comparisons for the six `upper` values
recorded by their integer bounds in `oscillation/certificates/mode.txt`
and the checked range of the shift. Only the first two premises are
program results. The per-cell identities and floating operation bounds
in `data` are separate mathematical inputs. -/
theorem cylinder_compression {E Piece : Type} [NormedAddCommGroup E] [NormedAddCommGroup Piece]
    (V C : ℕ → ℕ → E) (k : ℝ) (upper : ℕ → ℕ → ℝ)
    (hk : 0 < k ∧ k < 0.035)
    (hNano : ∀ l ≤ 1, ∀ j ∈ [0,1,3], upper l j < (nano l j) ^ 2)
    (data : ∀ l ≤ 1, ∀ j ∈ [0,1,3],
      ∃ (a b : Fin 952528 → ℂ) (W : Fin 952528 → ℝ),
      (binder_type% data in (compact_energy (Piece := Piece) ‖V l j - C l j‖ k
        (fun i => ‖a i - b i‖) W hk.2.le)) ∧
      (binder_type% data in (compact_nano a b W (upper l j)))) :
    ∀ l ≤ 1, ∀ j ∈ [0,1,3], ‖V l j - C l j‖ ≤ nano l j := by
  intro l hl j hj
  obtain ⟨a,b,W,he,hr⟩ := data l hl j hj
  have hs := compact_energy (Piece := Piece) ‖V l j - C l j‖ k (fun i => ‖a i - b i‖) W hk.2.le he
  apply le_of_sq_le_sq ((hs.trans (compact_nano a b W (upper l j) hr)).trans (hNano l hl j hj).le)
  unfold nano
  split_ifs <;> norm_num

#print axioms cylinder_compression
end Karman.Wake
