import Karman.JetPoly
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Pairing errors from rounding and perturbing both jet coefficients -/

namespace Karman.Wake.JetData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (k i j : ℕ)
    (R V dR dV : E) (hr : ‖R‖ ≤ rr k i) (hv : ‖V‖ ≤ vv (1 - k) j)
    (hdr : ‖dR‖ ≤ dr k i) (hdv : ‖dV‖ ≤ dv (1 - k) j)

include hr hv hdr hdv

private theorem pair_allowance_aux (z : ℂ)
    (hround : ‖inner ℂ V R - z‖ ≤
      0.00000001 * rr k i * vv (1 - k) j + 1 / 10 ^ 135) :
    ‖inner ℂ (V + dV) (R + dR) - z‖ ≤ allowance k i j := by
  have hV : ‖inner ℂ dV R‖ ≤ rr k i * dv (1 - k) j := by
    rw [mul_comm]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hdv hr (norm_nonneg _) ((norm_nonneg _).trans hdv))
  have hR : ‖inner ℂ (V + dV) dR‖ ≤ dr k i * (vv (1 - k) j + dv (1 - k) j) := by
    have hsum := (norm_add_le V dV).trans (add_le_add hv hdv)
    rw [mul_comm]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hsum hdr (norm_nonneg _) ((norm_nonneg _).trans hsum))
  have hpert := (norm_add_le _ _).trans (add_le_add hV hR)
  rw [inner_add_right, inner_add_left V dV R, add_assoc, add_comm (inner ℂ V R),
    add_sub_assoc]
  refine ((norm_add_le _ _).trans (add_le_add hpert hround)).trans ?_
  rw [← add_assoc, allowance]
  refine add_le_add (le_mul_of_one_le_right ?_ (by norm_num [up])) le_rfl
  exact add_nonneg ((norm_nonneg _).trans hpert)
    (mul_nonneg (mul_nonneg (by norm_num) ((norm_nonneg _).trans hr))
      ((norm_nonneg _).trans hv))

/-- The direct pairing is linear in the stress coefficient. -/
theorem pair_allowance
    (hround : ‖inner ℂ V R - pairing k i j‖ ≤
      0.00000001 * rr k i * vv (1 - k) j + 1 / 10 ^ 135) :
    ‖inner ℂ (V + dV) (R + dR) - pairing k i j‖ ≤ allowance k i j :=
  pair_allowance_aux k i j R V dR dV hr hv hdr hdv _ hround

/-- The adjoint pairing is conjugate-linear in the stress coefficient. -/
theorem pair_allowance_adjoint
    (hround : ‖inner ℂ R V - pairing k i j‖ ≤
      0.00000001 * rr k i * vv (1 - k) j + 1 / 10 ^ 135) :
    ‖inner ℂ (R + dR) (V + dV) - pairing k i j‖ ≤ allowance k i j := by
  rw [← Complex.norm_conj, map_sub, inner_conj_symm] at hround ⊢
  exact pair_allowance_aux k i j R V dR dV hr hv hdr hdv _ hround

theorem pair_allowance_conj
    (hround : ‖starRingEnd ℂ (inner ℂ V R) - pairing k i j‖ ≤
      0.00000001 * rr k i * vv (1 - k) j + 1 / 10 ^ 135) :
    ‖starRingEnd ℂ (inner ℂ (V + dV) (R + dR)) - pairing k i j‖ ≤ allowance k i j := by
  rw [inner_conj_symm] at hround ⊢
  exact pair_allowance_adjoint k i j R V dR dV hr hv hdr hdv hround

#print axioms pair_allowance
#print axioms pair_allowance_adjoint
#print axioms pair_allowance_conj

end Karman.Wake.JetData
