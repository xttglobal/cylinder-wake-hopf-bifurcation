import Karman.SignedBranch
import Karman.SignedProjection

/-! The local wake family from the projected residual along the signed branch. -/

open Filter Set MeasureTheory
open scoped Topology

namespace Karman.Wake

/-- The projection divided by squared amplitude tends to zero. Its real and
imaginary parts determine the two slopes needed to reparametrize the family. -/
theorem family_from_projection {b : ℝ → Flow} {l w q p : ℝ} {g m : ℂ}
    (hl : l ∈ Ioo 23.4639607 23.4639762) (hw : w ∈ Ioo 8.5560509 8.5560587)
    (hr : m.re ∈ Ioo 0.09567 0.09870) (hi : m.im ∈ Ioo 0.39844 0.40147)
    (hx : g.re ∈ Ioo 0.00156494 0.0043421) (hy : -g.im ∈ Ioo 0.0074500 0.0151670)
    (hp : p ∈ Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186))
    (L W : ℝ → ℝ) (P : ℝ → Oscillation)
    (hL : L 0 = l) (hW : W 0 = w) (al : AnalyticAt ℝ L 0) (aw : AnalyticAt ℝ W 0)
    (ev : ∀ᶠ x in 𝓝 (0:ℝ), L (-x) = L x ∧ W (-x) = W x)
    (proj : Tendsto (fun x : ℝ =>
       (x ^ 2 • g - (L x - l) • m + (W x - w) • Complex.I) / (x : ℂ) ^ 2)
       (𝓝[>] 0) (𝓝 0))
    (v : EnergySpace) (a c : Point → EuclideanSpace ℝ (Fin 2))
    (ha : MemLp a 2 dx) (hc : MemLp c 2 dx)
    (hv : ⇑v =ᵐ[spacetime] fun y => Real.cos y.1 • a y.2 - Real.sin y.1 • c y.2)
    (hn : (∫ x, ‖a x‖^2 + ‖c x‖^2 ∂dx) = p^2)
    (hY : ∀ᶠ x in 𝓝 (0:ℝ), Y (P x))
    (h0 : waveform (P 0) = 0) (hd : HasDerivAt (waveform ∘ P) v 0)
    (ht : Tendsto (fun x => size q (W 0) (W x) (P x)) (𝓝[>] 0) (𝓝 0))
    (hper : ∀ᶠ x in 𝓝[>] (0:ℝ), Periodic q (L x) (W x) (b (L x)).vel (P x))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t f u, |t-L 0| < η →
       size q (W 0) f u < η → Periodic q t f (b t).vel u →
       ∃ x ∈ Ioo 0 ε, t = L x ∧ f = W x ∧ Translate u (P x)) :
    Family q b l w := by
  obtain ⟨A, B, hA, hB, aA, aB, hAB, ht', hper', hu'⟩ :=
    galdi_square L W P al aw ev ht hper hu
  obtain ⟨E, he, de, hen⟩ := signed_energy v a c ha hc hv hn hY h0 hd
  have dA := aA.differentiableAt.hasDerivAt
  have dB := aB.differentiableAt.hasDerivAt
  have qL := square_quotient (L := L) (hAB.mono fun _ h => h.1.symm) (hA.trans hL) dA
  have qW := square_quotient (L := W) (hAB.mono fun _ h => h.2.symm) (hB.trans hW) dB
  have h := projected_slopes qL qW proj
  have hda : deriv A 0 = g.re / m.re := by
    have hreal := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.I_re,
      mul_zero, add_zero, Complex.zero_re] at hreal
    have hm : 0 < m.re := lt_trans (by norm_num) hr.1
    exact (eq_div_iff hm.ne').mpr (sub_eq_zero.mp hreal).symm
  have hdb : deriv B 0 = m.im * deriv A 0 + -g.im := by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul, Complex.I_im,
      mul_one, Complex.zero_im] at him
    rw [add_comm, ← eq_neg_iff_add_eq_zero, neg_sub, mul_comm (deriv A 0), sub_eq_add_neg] at him
    exact him
  rw [hda] at dA
  rw [hdb, hda] at dB
  rw [← hA.trans hL] at hl ⊢
  rw [← hB.trans hW] at hw ⊢
  obtain ⟨h₁, h₂, _, hs, hfreq, hk⟩ := side_bounds hl hw hr hi hx hy hp
  rw [← div_div] at hk
  exact family_of_amplitude (lt_trans (by norm_num) hl.1) (lt_trans (by norm_num) hw.1)
    aA aB dA dB de (lt_trans (by norm_num) h₁.1) (lt_trans (by norm_num) h₂.1)
    he hen ht' hper' hu' hs hfreq hk rfl hp h₁ h₂

#print axioms family_from_projection

end Karman.Wake
