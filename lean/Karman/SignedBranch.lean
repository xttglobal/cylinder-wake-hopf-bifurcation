import Karman.Family
import Karman.GaldiSquare
import Karman.Onset
import Karman.SignedEnergy

/-! The local wake family from the signed periodic branch and its first harmonic. -/

open Filter Set MeasureTheory
open scoped Topology

namespace Karman.Wake

/-- The reduced equation only needs to vanish on the signed branch. Its derivative
along nonnegative squared amplitudes determines the two observable slopes. -/
theorem family_from_signed {b : ℝ → Flow} {l w q p : ℝ} {g m : ℂ}
    (hl : l ∈ Ioo 23.4639607 23.4639762) (hw : w ∈ Ioo 8.5560509 8.5560587)
    (hr : m.re ∈ Ioo 0.09567 0.09870) (hi : m.im ∈ Ioo 0.39844 0.40147)
    (hx : g.re ∈ Ioo 0.00156494 0.0043421) (hy : -g.im ∈ Ioo 0.0074500 0.0151670)
    (hp : p ∈ Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186))
    (L W : ℝ → ℝ) (P : ℝ → Oscillation) (F : (ℝ × ℝ × ℝ) → ℂ)
    (d : (ℝ × ℝ × ℝ) →L[ℝ] ℂ)
    (hL : L 0 = l) (hW : W 0 = w) (al : AnalyticAt ℝ L 0) (aw : AnalyticAt ℝ W 0)
    (ev : ∀ᶠ x in 𝓝 (0:ℝ), L (-x) = L x ∧ W (-x) = W x)
    (df : HasFDerivAt F d (0,l,w))
    (dd : ∀ t, d t = t.1 • g - t.2.1 • m + t.2.2 • Complex.I)
    (hz : ∀ᶠ x in 𝓝 (0:ℝ), F (x^2,L x,W x) = 0)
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
  have hz' : ∀ᶠ s in 𝓝[≥] (0 : ℝ), F (s, A s, B s) = 0 := by
    have hsqrt := Real.continuous_sqrt.tendsto (0 : ℝ)
    rw [Real.sqrt_zero] at hsqrt
    filter_upwards [(hsqrt.eventually (hAB.and hz)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s h hs
    rw [Real.sq_sqrt (show 0 ≤ s from hs)] at h
    rw [h.1.1, h.1.2]
    exact h.2
  rw [← hA.trans hL] at hl df ⊢
  rw [← hB.trans hW] at hw df ⊢
  have dA := aA.differentiableAt.hasDerivAt
  have dB := aB.differentiableAt.hasDerivAt
  obtain ⟨hda, hdb, hs, hfreq, hk, ha', hc'⟩ := onset_derivatives df dd hz' dA dB hl hw hr hi hx hy hp
  exact family_of_amplitude (lt_trans (by norm_num) hl.1) (lt_trans (by norm_num) hw.1)
    aA aB dA dB de hda hdb he hen ht' hper' hu' hs hfreq hk rfl hp ha' hc'

#print axioms family_from_signed

end Karman.Wake
