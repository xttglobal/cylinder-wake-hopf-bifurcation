import Karman.EvenSeries
import Karman.Statement

/-! Passage from Galdi's signed amplitude to squared amplitude. -/

open Filter Set
open scoped Topology

namespace Karman.Wake

/-- Factor the two even observables through the square. Taking the positive square
root for the oscillation preserves smallness, periodicity and exhaustion up to phase. -/
theorem galdi_square {q : ℝ} {b : ℝ → Flow}
    (L W : ℝ → ℝ) (P : ℝ → Oscillation) (aL : AnalyticAt ℝ L 0) (aW : AnalyticAt ℝ W 0)
    (ev : ∀ᶠ x in 𝓝 (0:ℝ), L (-x) = L x ∧ W (-x) = W x)
    (ht : Tendsto (fun x => size q (W 0) (W x) (P x)) (𝓝[>] 0) (𝓝 0))
    (hper : ∀ᶠ x in 𝓝[>] (0:ℝ), Periodic q (L x) (W x) (b (L x)).vel (P x))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t f u, |t-L 0| < η →
       size q (W 0) f u < η → Periodic q t f (b t).vel u →
       ∃ x ∈ Ioo 0 ε, t = L x ∧ f = W x ∧ Translate u (P x)) :
    ∃ A B : ℝ → ℝ, A 0 = L 0 ∧ B 0 = W 0 ∧ AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧
      (∀ᶠ x in 𝓝 (0:ℝ), A (x^2) = L x ∧ B (x^2) = W x) ∧
      Tendsto (fun s => size q (B 0) (B s) ((P ∘ Real.sqrt) s)) (𝓝[>] 0) (𝓝 0) ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ), Periodic q (A s) (B s) (b (A s)).vel ((P ∘ Real.sqrt) s)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t f u, |t-A 0| < η →
         size q (B 0) f u < η → Periodic q t f (b t).vel u →
         ∃ s ∈ Ioo 0 ε, t = A s ∧ f = B s ∧ Translate u ((P ∘ Real.sqrt) s)) := by
  obtain ⟨A, aA, hA⟩ := square_analytic aL (ev.mono fun _ h => h.1)
  obtain ⟨B, aB, hB⟩ := square_analytic aW (ev.mono fun _ h => h.2)
  have hAB := hA.and hB
  have ⟨hA0, hB0⟩ : A 0 = L 0 ∧ B 0 = W 0 := by simpa using hAB.self_of_nhds
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hnear := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at hnear
      exact hnear.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.sqrt_pos.mpr hs
  have hid : ∀ᶠ s in 𝓝[>] (0:ℝ), A s = L (Real.sqrt s) ∧ B s = W (Real.sqrt s) := by
    filter_upwards [hsqrt.eventually (hAB.filter_mono nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with s h hs
    simpa only [Real.sq_sqrt (show 0 < s from hs).le] using h
  refine ⟨A, B, hA0, hB0, aA, aB, hAB, ?_, ?_, ?_⟩
  · refine (ht.comp hsqrt).congr' ?_
    filter_upwards [hid] with s h
    simp only [Function.comp_apply, hB0, h.2]
  · filter_upwards [hid, hsqrt.eventually hper] with s h hp
    simpa only [Function.comp_apply, h.1, h.2] using hp
  · intro ε hε
    -- Shrink the signed window before asking for the size cutoff.
    have hsq : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).pow 2
    have hwin : ∀ᶠ x in 𝓝[>] (0:ℝ), (A (x^2) = L x ∧ B (x^2) = W x) ∧ x^2 < ε :=
      (hAB.and (hsq.eventually_lt_const hε)).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hsub⟩ := (nhdsGT_basis 0).eventually_iff.mp hwin
    obtain ⟨η, hη, hex⟩ := hu δ hδ
    rw [hA0, hB0]
    refine ⟨η, hη, ?_⟩
    intro t f u hl hs hp
    obtain ⟨x, hx, ht', hf, htr⟩ := hex t f u hl hs hp
    obtain ⟨⟨ha, hb⟩, hlt⟩ := hsub hx
    refine ⟨x^2, ⟨pow_pos hx.1 2, hlt⟩, ht'.trans ha.symm, hf.trans hb.symm, ?_⟩
    simpa only [Function.comp_apply, Real.sqrt_sq hx.1.le] using htr

#print axioms galdi_square

end Karman.Wake
