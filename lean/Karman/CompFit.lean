import Karman.PairData

/-! # Compression of the three reference coefficients
The linear and quadratic terms use jet indices 1 and 3 respectively.
The six error numerators are the nano table in the mode certificate.
-/
noncomputable section
namespace Karman.Wake

def nano (k i : ℕ) : ℝ :=
  if k = 0 then (if i = 0 then 28708 else if i = 1 then 20973 else 12957) / 10^9
  else (if i = 0 then 29170 else if i = 1 then 21571 else 14806) / 10^9

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def compTrial (v : ℕ → E) :=
  v 0 + (pairS : ℂ) • v 1 + (pairS : ℂ)^2 • v 3

private theorem comp_tail_le {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖(pairS : ℂ) • x + (pairS : ℂ)^2 • y‖ ≤ |pairS| * a + |pairS|^2 * b := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (sq_nonneg _))

theorem comp_fit (k : ℕ) (v c : ℕ → E)
    (h : ∀ j ∈ [0,1,3], ‖v j - c j‖ ≤ nano k j) :
    ‖compTrial v - compTrial c‖ ≤ pairComp k := by
  have hcost : pairComp k = nano k 0 + (|pairS| * nano k 1 + |pairS|^2 * nano k 3) := by
    rw [← add_assoc, mul_comm |pairS|, mul_comm (|pairS|^2)]
    by_cases hk : k = 0 <;> simp [pairComp, nano, hk]
  rw [hcost, compTrial, compTrial, add_sub_add_comm, add_sub_add_comm,
    ← smul_sub, ← smul_sub, add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (h 0 (by decide))
    (comp_tail_le (h 1 (by decide)) (h 3 (by decide))))

def compCost : ℝ := 0.00003467 + (|pairS| * (pairCost 0 1 + nano 0 1) +
  |pairS|^2 * (pairCost 0 3 + nano 0 3))

theorem comp_size (v c : ℕ → E)
    (h : ∀ j ∈ [0,1,3], ‖v j - c j‖ ≤ nano 0 j)
    (hv : ∀ i ∈ Finset.range 6, ‖v i‖ ≤ pairCost 0 i)
    (hp : compCost < 0.000282) : ‖compTrial c - c 0‖ ≤ 0.000282 - 0.00003467 := by
  have hc (i : ℕ) (hi : i ∈ [0,1,3]) (hi6 : i ∈ Finset.range 6) :
      ‖c i‖ ≤ pairCost 0 i + nano 0 i := by
    calc
      ‖c i‖ = ‖v i - (v i - c i)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v i‖ + ‖v i - c i‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hv i hi6) (h i hi)
  rw [compTrial, add_assoc, add_sub_cancel_left]
  unfold compCost at hp
  rw [add_comm] at hp
  exact (comp_tail_le (hc 1 (by decide) (by decide)) (hc 3 (by decide) (by decide))).trans
    (le_sub_iff_add_le.mpr hp.le)

#print axioms comp_fit
#print axioms comp_size

end Karman.Wake
