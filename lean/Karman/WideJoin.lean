import Karman.WideAxis
import Karman.WideRes
import Karman.MassChange
import Karman.StreamPencil
import Karman.JetProjection

/-! # Reference-column and trial residuals on a common parameter disc -/
namespace Karman.Wake
open JetData Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Only the smaller padding in jetcheck.py is needed for the absolute norms. -/
theorem wide_stress (R : ℕ → ℕ → E)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (em : E →ₗᵢ[ℂ] F) (rT r₀ : ℕ → ℕ → F)
    (h : ∀ k ≤ 1, ∀ i ∈ Finset.range 13,
      (∀ u, inner ℂ u (R k i) = inner ℂ (em u) (rT k i)) ∧
      ‖r₀ k i‖ ≤ 1.00000001 * rr k i ∧ ‖rT k i - r₀ k i‖ ≤ 1.00000001 * dr k i) :
    ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ‖R k i‖ ≤ checkR k i := by
  intro k hk i hi
  obtain ⟨hp,hr,he⟩ := h k hk i hi
  exact (jet_pair_proj em _ 0 _ hp).1.trans (jet_trial _ _ _ _ hr he)

/-- The spectral parameter perturbs the reference by the mass term only.
The residual on the axis and on the full bidisc uses the same error bound. -/
theorem wide_join [CompleteSpace E] (A : StreamPencil E) (V R : ℕ → ℕ → E)
    (s : ℂ) (hs : ‖s‖ ≤ 1)
    (hv : ∀ k ≤ 1, ∀ i ∈ Finset.range 6, ‖V k i‖ ≤ checkV k i)
    (hb : ∀ k ≤ 1, checkBase k ≤ ‖V k 0‖)
    (hr : ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ‖R k i‖ ≤ checkR k i)
    (hl : ∀ k ≤ 1, 0.98 * 1.00000001 < checkLow k)
    (hu : ‖A.u‖ = 1) (hz : ‖A.z‖ = 1)
    (hU : ∀ t : ℂ, A.U t = ∑ i ∈ Finset.range 6, monoC s t i • V 0 i)
    (hZ : ∀ t : ℂ, A.Z t = ∑ i ∈ Finset.range 6, monoC (star s) t i • V 1 i)
    (href : ∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ι : E →ₗ[ℂ] F) (c a b d e p q : ℝ) (hc : 0 < c)
    (hi : ∀ x, ‖ι x‖ ≤ ‖x‖ / c)
    (hm : ∀ x y, inner ℂ y (A.M x) = (T0 : ℂ) * inner ℂ (ι y) (ι x))
    (ha : ‖ι (A.U 0)‖ ≤ a) (hb' : ‖ι (A.Z 0)‖ ≤ b)
    (hcol : refCheck 0 d (T0*a/c) < 0.0128 ∧ refCheck 1 e (T0*b/c) < 0.0054)
    (hfull : totalCheck 0 d < p ∧ totalCheck 1 e < q)
    (he : ∀ t ∈ closedBall (0:ℂ) 1,
      ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i‖ ≤ d ∧
      ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
        ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • R 1 i‖ ≤ e)
    (t : ℂ) (ht : t ∈ closedBall (0:ℂ) 1) :
    ‖A.op t A.u‖ ≤ 0.0128 ∧ ‖ContinuousLinearMap.adjoint (A.op t) A.z‖ ≤ 0.0054 ∧
    ‖A.op t (A.U t)‖ ≤ p ∧ ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ q := by
  have ht' := mem_closedBall_zero_iff.mp ht
  have hs' := (norm_star s).le.trans hs
  have lo := wide_axis 0 _ s A.U hs (hv 0 (by decide)) (hb 0 (by decide)) hU
  have lo' := wide_axis 1 _ (star s) A.Z hs' (hv 1 le_rfl) (hb 1 le_rfl) hZ
  obtain ⟨r,r',hu',hz'⟩ := href
  obtain ⟨hu₀,hz₀⟩ := he 0 (mem_closedBall_self (by norm_num))
  simp only [StreamPencil.op, zero_smul, add_zero, star_zero] at hu₀ hz₀
  obtain ⟨hmu,hmz⟩ := mass_change A.L A.M ι (A.U 0) (A.Z 0) t a b c hc ht' hi hm ha hb'
  obtain ⟨hu₁,hu₂⟩ := wide_res 0 (R 0) s t A.U (A.op t) A.L A.u d _ _ _ hs ht'
    (hr 0 (by decide)) (hl 0 (by decide)) lo ⟨r,hu'⟩ hu (he t ht).1 hu₀ hmu hcol.1 hfull.1
  obtain ⟨hz₁,hz₂⟩ := wide_res 1 (R 1) (star s) (star t) A.Z (ContinuousLinearMap.adjoint (A.op t))
    (ContinuousLinearMap.adjoint A.L) A.z e _ _ _ hs' ((norm_star _).le.trans ht')
    (hr 1 le_rfl) (hl 1 le_rfl) lo' ⟨r',hz'⟩ hz (he t ht).2 hz₀ hmz hcol.2 hfull.2
  exact ⟨hu₁,hz₁,hu₂,hz₂⟩

#print axioms wide_stress
#print axioms wide_join
end Karman.Wake
