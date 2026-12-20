import Karman.Statement
import Karman.Observable
import Karman.BranchSt

/-! Reparametrization of a locally exhaustive periodic branch by length. -/

open Filter Set
open scoped Topology

namespace Karman.Wake

/-- An analytic parameter with positive length and frequency derivatives supplies the
right-hand family, including uniqueness up to phase and the three measured slopes. -/
theorem family_of_amplitude {q : ℝ} {b : ℝ → Flow} {L W E : ℝ → ℝ} {P : ℝ → Oscillation}
    {a c e : ℝ} (hl : 0 < L 0) (hw : 0 < W 0)
    (al : AnalyticAt ℝ L 0) (aw : AnalyticAt ℝ W 0)
    (dl : HasDerivAt L a 0) (dw : HasDerivAt W c 0) (de : HasDerivAt E e 0)
    (ha : 0 < a) (hc : 0 < c) (he : E 0 = 0)
    (en : ∀ᶠ s in 𝓝[≥] (0:ℝ), K (P s) = E s)
    (ht : Tendsto (fun s => size q (W 0) (W s) (P s)) (𝓝[>] 0) (𝓝 0))
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), Periodic q (L s) (W s) (b (L s)).vel (P s))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t f u, |t-L 0| < η →
       size q (W 0) f u < η → Periodic q t f (b t).vel u →
       ∃ s ∈ Set.Ioo 0 ε, t = L s ∧ f = W s ∧ Translate u (P s))
    (hs : (c/a - W 0/L 0)/(2*Real.pi*L 0) ∈ Set.Ioo 0.001342 0.006739)
    (hv : c/a ∈ Set.Ioo 0.5625 1.3581) (hk : e/a ∈ Set.Ioo 17.87 51.40)
    {p : ℝ} (hep : e = p ^ 2 / 4) (hpr : p ∈ Set.Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186))
    (ha' : a ∈ Set.Ioo 0.01584 0.04542) (hc' : c ∈ Set.Ioo 0.01375 0.03341) :
    Family q b (L 0) (W 0) := by
  obtain ⟨S, h0, hS, hleft, hright, hsign, dW, dE, d, hd, hm, hmSt⟩ :=
    branch_st al aw dl dw de ha hc hl (lt_trans (by norm_num) hs.1)
  have hSc : Tendsto S (𝓝 (L 0)) (𝓝 0) := by simpa only [h0] using hS.tendsto
  have hSgt : Tendsto S (𝓝[>] (L 0)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hSc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h hlt
    exact h.mpr hlt
  have hSge : Tendsto S (𝓝[≥] (L 0)) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hSc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h hle
    rcases (show L 0 ≤ t from hle).eq_or_lt with rfl | hlt
    · exact h0.ge
    · exact (h.mpr hlt).le
  -- Choose the amplitude window for exhaustion before choosing the size cutoff.
  have hlocal : ∀ᶠ s in 𝓝[>] (0 : ℝ), S (L s) = s ∧ L 0 < L s := by
    filter_upwards [hleft.filter_mono nhdsWithin_le_nhds,
      (dl.continuousAt.eventually hsign).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hl' h hs'
    exact ⟨hl', h.mp (hl'.symm ▸ (show 0 < s from hs'))⟩
  obtain ⟨ε, hε, hinc⟩ := (nhdsGT_basis 0).eventually_iff.mp hlocal
  obtain ⟨η, hη, hex⟩ := hu ε hε
  have hsol : ∀ᶠ t in 𝓝[>] (L 0), Periodic q t (W (S t)) (b t).vel (P (S t)) ∧
      size q (W 0) (W (S t)) (P (S t)) < η := by
    filter_upwards [hSgt.eventually hp, hright.filter_mono nhdsWithin_le_nhds,
      (ht.comp hSgt).eventually_lt_const hη] with t hp' hr ht'
    exact ⟨by simpa only [hr] using hp', ht'⟩
  obtain ⟨u, hu', hsol'⟩ := (nhdsGT_basis (L 0)).eventually_iff.mp hsol
  let δ := min d (min η (u - L 0))
  have hδ : 0 < δ := lt_min hd (lt_min hη (sub_pos.mpr hu'))
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have huδ : L 0 + δ ≤ u :=
    le_sub_iff_add_le'.mp ((min_le_right _ _).trans (min_le_right _ _))
  have hm' : StrictMonoOn (W ∘ S) (Icc (L 0) (L 0 + δ)) :=
    hm.mono (fun _ hx => ⟨hx.1, hx.2.trans (add_le_add_right (min_le_left _ _) _)⟩)
  have hw0 : (W ∘ S) (L 0) = W 0 := congrArg W h0
  refine ⟨P ∘ S, W ∘ S, δ, η, hδ, hη, hw0, ?_, ht.comp hSgt, ?_, ?_, hm',
    hmSt.mono (fun _ hx => ⟨hx.1, hx.2.trans (add_le_add_right (min_le_left _ _) _)⟩),
    period_decreases (hw0.symm ▸ hw) hm', _, _, _, strouhal_deriv hl dW,
    dW.hasDerivWithinAt, ?_, ?_, hv, hk, ?_⟩
  · simp only [Function.comp_apply, h0, en.self_of_nhdsWithin self_mem_Ici, he]
  · exact fun t ht' => hsol' ⟨ht'.1, ht'.2.trans_le huδ⟩
  · intro t f v ht' hv' hp'
    obtain ⟨s, hmem, rfl, rfl, htr⟩ := hex t f v (ht'.trans_le hδη) hv' hp'
    obtain ⟨hinv, hlt⟩ := hinc hmem
    exact ⟨hlt, (congrArg W hinv).symm, by simpa only [Function.comp_apply, hinv] using htr⟩
  · exact dE.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (hSge.eventually en) self_mem_Ici
  · rw [hw0]
    exact hs
  · refine ⟨L, W, P, a, c, p, rfl, rfl, dl, dw, ?_, ?_, hpr, ha', hc'⟩
    · filter_upwards [hlocal] with s hs
      exact ⟨congrArg P hs.1, congrArg W hs.1⟩
    · rw [← hep]
      exact de.hasDerivWithinAt.congr_of_eventuallyEq_of_mem en self_mem_Ici

#print axioms family_of_amplitude

end Karman.Wake
