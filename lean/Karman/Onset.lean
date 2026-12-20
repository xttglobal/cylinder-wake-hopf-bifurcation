import Karman.Statement
import Karman.Crossing
import Karman.Side
import Karman.Coefficient

/-! Joining the crossing argument and the amplitude derivative calculation. -/
noncomputable section
namespace Karman.Wake
open Filter Set
open scoped Topology Real ComplexConjugate

theorem crossing_of_enclosures {b : ℝ → Flow} {μ : ℝ → ℂ}
    (pair : ∀ t ∈ J, Simple t (b t).vel (μ t) ∧ Simple t (b t).vel (conj (μ t)) ∧
      0 < (μ t).im ∧ DifferentiableAt ℝ μ t ∧ 0.007 < (deriv μ t).re)
    (lo : (μ 23.463916).re < 0) (hi : 0 < (μ 23.464021).re)
    (tight : ∀ t ∈ Ioo 23.463916 23.464021, (μ t).re = 0 →
       t ∈ Ioo 23.4639607 23.4639762 ∧ (μ t).im ∈ Ioo 8.5560509 8.5560587)
    (harmonics : ∀ t ∈ Ioo 23.4639607 23.4639762, (μ t).re = 0 →
      ∀ k : ℕ, 2 ≤ k → Resolvent t (b t).vel (k * μ t)) :
    ∃ l w, Crossing b μ l w := by
  obtain ⟨_, l, hbr, hz, hu, hs, hd⟩ := crossing_unique
    (fun t ht => (pair t ht).2.2.2.1) (fun t ht => (pair t ht).2.2.2.2) lo hi
  obtain ⟨hl, hw⟩ := tight l hbr hz
  have hj : l ∈ J :=
    ⟨le_trans (by norm_num) hbr.1.le, le_trans hbr.2.le (by norm_num)⟩
  have eq : μ l = (μ l).im * Complex.I := by
    apply Complex.ext <;> simp [hz]
  refine ⟨l, (μ l).im, pair, hj, eq, hu, hs, ?_, hd, hl, hw, ?_⟩
  · have hp := pair l hj
    refine ⟨hp.2.2.1, ?_, ?_⟩
    · rw [← eq]
      exact hp.1
    · rw [← eq]
      exact harmonics l hl hz
  · constructor <;> linarith only [hl.1, hl.2]

theorem onset_st {l w : ℝ} (hl : l ∈ Ioo 23.4639607 23.4639762)
    (hw : w ∈ Ioo 8.5560509 8.5560587) : St l w ∈ Ioo 0.11607050 0.11607069 := by
  have denom : 0 < π * l := mul_pos Real.pi_pos (lt_trans (by norm_num) hl.1)
  have plo := Real.pi_gt_d20
  have phi := Real.pi_lt_d20
  constructor
  · apply (lt_div_iff₀ denom).2
    have h := mul_lt_mul_of_pos_right phi (lt_trans (by norm_num : (0 : ℝ) < 23.4639607) hl.1)
    linarith only [h, hl.2, hw.1]
  · apply (div_lt_iff₀ denom).2
    have h := mul_lt_mul_of_pos_right plo (lt_trans (by norm_num : (0 : ℝ) < 23.4639607) hl.1)
    linarith only [h, hl.1, hw.2]

/-- Only the first derivative of the reduced equation is needed for the signs. -/
theorem onset_derivatives {F : (ℝ × ℝ × ℝ) → ℂ} {L W : ℝ → ℝ} {a c p : ℝ} {v g : ℂ}
    {d : (ℝ × ℝ × ℝ) →L[ℝ] ℂ}
    (hd : HasFDerivAt F d (0, L 0, W 0))
    (hf : ∀ t, d t = t.1 • g - t.2.1 • v + t.2.2 • Complex.I)
    (hz : ∀ᶠ s in 𝓝[≥] (0 : ℝ), F (s, L s, W s) = 0)
    (dl : HasDerivAt L a 0) (dw : HasDerivAt W c 0)
    (hl : L 0 ∈ Ioo 23.4639607 23.4639762) (hw : W 0 ∈ Ioo 8.5560509 8.5560587)
    (hr : v.re ∈ Ioo 0.09567 0.09870) (hi : v.im ∈ Ioo 0.39844 0.40147)
    (hx : g.re ∈ Ioo 0.00156494 0.0043421) (hy : -g.im ∈ Ioo 0.0074500 0.0151670)
    (hp : p ∈ Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186)) :
    0 < a ∧ 0 < c ∧ (c/a - W 0/L 0)/(2*π*L 0) ∈ Ioo 0.001342 0.006739 ∧
    c/a ∈ Ioo 0.5625 1.3581 ∧ (p^2/4)/a ∈ Ioo 17.87 51.40 ∧
    a ∈ Ioo 0.01584 0.04542 ∧ c ∈ Ioo 0.01375 0.03341 := by
  obtain ⟨ha, hc⟩ := hopf_slopes hd hf hz dl dw (lt_trans (by norm_num) hr.1)
  rw [div_div (p^2) 4 a, hc, ha]
  obtain ⟨ha', hb', _, hs, hv, he⟩ := side_bounds hl hw hr hi hx hy hp
  exact ⟨lt_trans (by norm_num) ha'.1, lt_trans (by norm_num) hb'.1, hs, hv, he, ha', hb'⟩

#print axioms crossing_of_enclosures
#print axioms onset_st
#print axioms onset_derivatives
end Karman.Wake
