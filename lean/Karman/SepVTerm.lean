import Karman.SepRowFlat

/-! # The V-term of the separation certificate

The separation program adds to |Φ|² the stream term |V|², V = (a·f₅ΔΨ, v_m Ψ_ξ, v_m Ψ_θ), a = fl(.2), v_m² = a²κ + m²,
m = fl(.15) (`separation.py:22–28`, element.cpp `prepare`; `factorisation-spec.md` §2). With the stream's flat
features F = `streamFlat κ Ψ` = (e^{−ξ}ΔΨ, √κΨ_ξ, √κΨ_θ) this is V = `scaleS a (v_m/√κ) F`. This module proves, for any
flat triple F with em v = flatFeature F (even) or flatFeatureO F (odd):

  ∫_{(0,∞)×(0,π)} Σ_s |scaleS c₁ (√(c₁²κ + c₂²)/√κ) F|² = c₁²‖v‖² + c₂²‖ι v‖²,

which is the V-term c₁²‖v‖² + c₂² m(v)² of the factorisation clause. Design: no splitting of integrals; the
rescaled triple has flat feature (c₁·curl v, v_m·ι v) slot by slot, whose norm is computed in L² × L².
-/

noncomputable section
namespace Karman.Wake
namespace SepV
open MeasureTheory Set
open VK Stress LowCells

/-- Slot scaling of a flat triple: (c F₀, μ F₁, μ F₂). -/
def scaleS (c μ : ℂ) (F : Flat) : Flat :=
  ![fun ξ θ => c * F 0 ξ θ, fun ξ θ => μ * F 1 ξ θ, fun ξ θ => μ * F 2 ξ θ]

lemma curlFnFull_scaleS (c μ : ℂ) (F : Flat) : curlFnFull (scaleS c μ F) = c • curlFnFull F := by
  funext x; simp only [curlFnFull, scaleS, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; ring

lemma velFnFull_scaleS (c μ : ℂ) (F : Flat) : velFnFull (scaleS c μ F) = μ • velFnFull F := by
  funext x; ext k; fin_cases k <;>
    simp [velFnFull, scaleS, Matrix.cons_val_one, Matrix.cons_val_two] <;> ring

lemma evenExt_scaleS (c μ : ℂ) (F : Flat) : flatEvenExt (scaleS c μ F) = scaleS c μ (flatEvenExt F) := by
  funext s ξ θ; fin_cases s <;> simp [flatEvenExt, scaleS] <;> ring

lemma oddExt_scaleS (c μ : ℂ) (F : Flat) : flatOddExt (scaleS c μ F) = scaleS c μ (flatOddExt F) := by
  funext s ξ θ; fin_cases s <;> simp [flatOddExt, scaleS] <;> ring

lemma fl2Full_scaleS (c μ : ℂ) {F : Flat} (h : FL2Full F) : FL2Full (scaleS c μ F) :=
  ⟨by rw [curlFnFull_scaleS]; exact h.1.const_smul c, by rw [velFnFull_scaleS]; exact h.2.const_smul μ⟩

/-- The flat feature of a slot-scaled triple. -/
lemma flatFeatureFull_scaleS (c μ : ℂ) {F : Flat} (h : FL2Full F) :
    flatFeatureFull (scaleS c μ F) =
      WithLp.toLp 2 (c • (WithLp.ofLp (flatFeatureFull F)).1, μ • (WithLp.ofLp (flatFeatureFull F)).2) := by
  rw [flatFeatureFull_of (fl2Full_scaleS c μ h), flatFeatureFull_of h]
  congr 1
  refine Prod.ext ?_ ?_
  · show _ = c • h.1.toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr (fl2Full_scaleS c μ h).1 (h.1.const_smul c)
      (ae_of_all _ fun x => by rw [curlFnFull_scaleS])
  · show _ = μ • h.2.toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr (fl2Full_scaleS c μ h).2 (h.2.const_smul μ)
      (ae_of_all _ fun x => by rw [velFnFull_scaleS])

variable {κ : ℝ} [Fact (0 < κ)]

/-- **The V-term on the full strip**: if em v = flatFeatureFull G, the triple scaled by (c₁, √(c₁²κ + c₂²)/√κ)
has ‖flatFeatureFull‖² = c₁²‖v‖² + c₂²‖ι v‖². -/
theorem norm_scaleS_full (v : Vκ κ) {G : Flat} (hG : FL2Full G) (hv : em κ v = flatFeatureFull G) (c₁ c₂ : ℝ) :
    ‖flatFeatureFull (scaleS (c₁ : ℂ) (((Real.sqrt (c₁ ^ 2 * κ + c₂ ^ 2) / Real.sqrt κ : ℝ)) : ℂ) G)‖ ^ 2 =
      c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖ι κ v‖ ^ 2 := by
  have hκ : 0 < κ := Fact.out
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  set μ : ℝ := Real.sqrt (c₁ ^ 2 * κ + c₂ ^ 2) / Real.sqrt κ with hμ
  rw [flatFeatureFull_scaleS _ _ hG, ← hv, em_apply]
  simp only [WithLp.ofLp_toLp]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [norm_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  have hv2 : ‖v‖ ^ 2 = ‖curlMap κ v‖ ^ 2 + κ * ‖ι κ v‖ ^ 2 := by
    have := (em κ).norm_map v
    rw [← this, em_apply, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [norm_smul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hκ.le]
  have hμ2 : μ ^ 2 * Real.sqrt κ ^ 2 = c₁ ^ 2 * κ + c₂ ^ 2 := by
    rw [hμ, div_pow, div_mul_cancel₀ _ (by positivity), Real.sq_sqrt (by positivity)]
  rw [hv2]
  nlinarith [hμ2]

/-- **The V-term, even parity** (program parity 'e'): with em v = flatFeature F,
∫_{upper half strip} |scaleS c₁ (√(c₁²κ + c₂²)/√κ) F|² = c₁²‖v‖² + c₂²‖ι v‖². -/
theorem vterm_even (v : Vκ κ) {F : Flat} (hF : FL2 F) (hv : em κ v = flatFeature F) (c₁ c₂ : ℝ) :
    ∫ q in upperQ, ∑ s : Fin 3,
      ‖scaleS (c₁ : ℂ) (((Real.sqrt (c₁ ^ 2 * κ + c₂ ^ 2) / Real.sqrt κ : ℝ)) : ℂ) F s q.1 q.2‖ ^ 2 =
      c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖ι κ v‖ ^ 2 := by
  have hF' := (fl2_iff_full F).1 hF
  have hS : FL2 (scaleS (c₁ : ℂ) (((Real.sqrt (c₁ ^ 2 * κ + c₂ ^ 2) / Real.sqrt κ : ℝ)) : ℂ) F) := by
    rw [fl2_iff_full, evenExt_scaleS]; exact fl2Full_scaleS _ _ hF'
  rw [← norm_flatFeature_half _ hS, flatFeature_eq_full, evenExt_scaleS]
  rw [flatFeature_eq_full] at hv
  exact norm_scaleS_full v hF' hv c₁ c₂

/-- **The V-term, odd parity** (program parity 'o'): with em v = flatFeatureO F. -/
theorem vterm_odd (v : Vκ κ) {F : Flat} (hF : FL2Full (flatOddExt F)) (hv : em κ v = flatFeatureO F)
    (c₁ c₂ : ℝ) :
    ∫ q in upperQ, ∑ s : Fin 3,
      ‖scaleS (c₁ : ℂ) (((Real.sqrt (c₁ ^ 2 * κ + c₂ ^ 2) / Real.sqrt κ : ℝ)) : ℂ) F s q.1 q.2‖ ^ 2 =
      c₁ ^ 2 * ‖v‖ ^ 2 + c₂ ^ 2 * ‖ι κ v‖ ^ 2 := by
  have hS : FL2Full (flatOddExt (scaleS (c₁ : ℂ)
      (((Real.sqrt (c₁ ^ 2 * κ + c₂ ^ 2) / Real.sqrt κ : ℝ)) : ℂ) F)) := by
    rw [oddExt_scaleS]; exact fl2Full_scaleS _ _ hF
  rw [← norm_flatFeatureO_half _ hS, flatFeatureO, oddExt_scaleS]
  exact norm_scaleS_full v hF hv c₁ c₂

end SepV
end Karman.Wake

#print axioms Karman.Wake.SepV.norm_scaleS_full
#print axioms Karman.Wake.SepV.vterm_even
#print axioms Karman.Wake.SepV.vterm_odd
