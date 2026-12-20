import Karman.ConvPtCalc
import Karman.BaseTame2

/-! # The flat base fields through the Cartesian derivatives of the base stream

At a point `x = ef ξ (σθ)` of Ω off the axis (`σ = ±1` the sign of `x₂`, `0 < θ < π`):

* `baseFlat_fold`: `baseFlat l s θ = σ Ψ(ef s (σθ))` (Ψ = `baseStream l` is odd across the axis);
* `baseXi_jet`, `baseTh_jet`: `Ψ_ξ(ξ, θ) = σ DΨ(x) x`, `Ψ_θ(ξ, θ) = DΨ(x) (rot x)` where Ψ is differentiable at x;
* `baseLap_jet`: `Ψ_ξξ + Ψ_θθ = σ (D²Ψ(x) x x + D²Ψ(x) (rot x) (rot x))` where Ψ is C¹ near x and DΨ is
  differentiable at x;
* `contDiffAt_baseStream`: Ψ is C² at x when `(log r, polarAngle x)` avoids the lines of `MatchedTame2`.
-/

noncomputable section
namespace Karman.Wake
namespace ConvPt
open Set Filter Topology Real
open Karman.Wake.BaseBound Karman.Wake.Stress

lemma baseStream_reflect (l : ℝ) {y : Point} (hy : y.2 ≠ 0) :
    baseStream l (y.1, -y.2) = -baseStream l y := by
  unfold baseStream
  dsimp only
  simp only [neg_sq]
  split_ifs <;> first | (exfalso; linarith) | (exfalso; exact hy (by linarith)) | ring1

lemma ef_neg_snd (s t : ℝ) : ef s (-t) = ((ef s t).1, -(ef s t).2) := by
  simp [ef, Real.cos_neg, Real.sin_neg]

lemma baseFlat_fold (l : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s : ℝ) {t : ℝ} (ht : Real.sin t ≠ 0) :
    baseFlat l s t = σ * baseStream l (ef s (σ * t)) := by
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul]; rfl
  · rw [neg_one_mul, neg_one_mul, ef_neg_snd,
      baseStream_reflect l (y := ef s t) (mul_ne_zero (Real.exp_pos s).ne' ht), neg_neg]
    rfl

lemma sigma_mul_self {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

section Jets
variable (l : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
include hσ

theorem hasDerivAt_baseFlat_fst {s t : ℝ} (ht : Real.sin t ≠ 0)
    (hd : DifferentiableAt ℝ (baseStream l) (ef s (σ * t))) :
    HasDerivAt (fun s => baseFlat l s t)
      (σ * fderiv ℝ (baseStream l) (ef s (σ * t)) (ef s (σ * t))) s := by
  have e : (fun s => baseFlat l s t) = fun s => σ * baseStream l (ef s (σ * t)) :=
    funext fun s => baseFlat_fold l hσ s ht
  rw [e]
  exact (hasDerivAt_line_fst hd).const_mul σ

theorem hasDerivAt_baseFlat_snd {s t : ℝ} (h0 : 0 < t) (hπ : t < π)
    (hd : DifferentiableAt ℝ (baseStream l) (ef s (σ * t))) :
    HasDerivAt (fun t => baseFlat l s t)
      (fderiv ℝ (baseStream l) (ef s (σ * t)) (rotL (ef s (σ * t)))) t := by
  have e : (fun t => baseFlat l s t) =ᶠ[𝓝 t] fun t => σ * baseStream l (ef s (σ * t)) := by
    filter_upwards [Ioo_mem_nhds h0 hπ] with t' ht'
    exact baseFlat_fold l hσ s (Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2).ne'
  have h := (hasDerivAt_line_snd hd).const_mul σ
  rw [smul_eq_mul, ← mul_assoc, sigma_mul_self hσ, one_mul] at h
  exact h.congr_of_eventuallyEq e

theorem baseXi_jet {ξ θ : ℝ} (ht : Real.sin θ ≠ 0)
    (hd : DifferentiableAt ℝ (baseStream l) (ef ξ (σ * θ))) :
    baseXi l ξ θ = σ * fderiv ℝ (baseStream l) (ef ξ (σ * θ)) (ef ξ (σ * θ)) :=
  (hasDerivAt_baseFlat_fst l hσ ht hd).deriv

theorem baseTh_jet {ξ θ : ℝ} (h0 : 0 < θ) (hπ : θ < π)
    (hd : DifferentiableAt ℝ (baseStream l) (ef ξ (σ * θ))) :
    baseTh l ξ θ = fderiv ℝ (baseStream l) (ef ξ (σ * θ)) (rotL (ef ξ (σ * θ))) :=
  (hasDerivAt_baseFlat_snd l hσ h0 hπ hd).deriv

theorem baseLap_jet {ξ θ : ℝ} (h0 : 0 < θ) (hπ : θ < π)
    (hev : ∀ᶠ y in 𝓝 (ef ξ (σ * θ)), DifferentiableAt ℝ (baseStream l) y)
    (h2 : DifferentiableAt ℝ (fderiv ℝ (baseStream l)) (ef ξ (σ * θ))) :
    baseLap l ξ θ = σ * (fderiv ℝ (fderiv ℝ (baseStream l)) (ef ξ (σ * θ)) (ef ξ (σ * θ))
        (ef ξ (σ * θ)) +
      fderiv ℝ (fderiv ℝ (baseStream l)) (ef ξ (σ * θ)) (rotL (ef ξ (σ * θ)))
        (rotL (ef ξ (σ * θ)))) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have e1 : (fun s => baseXi l s θ) =ᶠ[𝓝 ξ]
      fun s => σ * fderiv ℝ (baseStream l) (ef s (σ * θ)) (ef s (σ * θ)) := by
    filter_upwards [(continuous_ef_fst (σ * θ)).continuousAt.tendsto.eventually hev] with s hs
    exact baseXi_jet l hσ hsin hs
  have d1 := ((hasDerivAt_dline_fst h2).const_mul σ).congr_of_eventuallyEq e1
  have e2 : (fun t => baseTh l ξ t) =ᶠ[𝓝 θ]
      fun t => fderiv ℝ (baseStream l) (ef ξ (σ * t)) (rotL (ef ξ (σ * t))) := by
    filter_upwards [Ioo_mem_nhds h0 hπ,
      (continuous_ef_snd ξ σ).continuousAt.tendsto.eventually hev] with t ht hd
    exact baseTh_jet l hσ ht.1 ht.2 hd
  have d2 := (hasDerivAt_dline_snd h2).congr_of_eventuallyEq e2
  rw [baseLap, d1.deriv, d2.deriv, smul_eq_mul, smul_eq_mul]
  ring

end Jets

/-- What `ContDiffAt ℝ 2` gives at a point: C¹ nearby, `DF` differentiable at the point, `D²F` symmetric. -/
lemma of_contDiffAt_two {F : Point → ℝ} {x : Point} (h : ContDiffAt ℝ 2 F x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y) ∧ DifferentiableAt ℝ (fderiv ℝ F) x ∧
      ∀ v w, fderiv ℝ (fderiv ℝ F) x v w = fderiv ℝ (fderiv ℝ F) x w v := by
  refine ⟨?_, (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num),
    h.isSymmSndFDerivAt (by simp)⟩
  filter_upwards [h.eventually (by simp)] with y hy
  exact hy.differentiableAt (by norm_num)

/-- **The base stream is C² at a point of Ω off the axis whose polar coordinates avoid the lines of
`MatchedTame2`.** -/
theorem contDiffAt_baseStream (l : ℝ) {K T : Finset ℝ}
    (hKT : ∀ q ∈ strip, q.1 ∉ K → q.2 ∉ T → ContDiffAt ℝ 2 (pm l) q)
    {x : Point} (hr : 1 < radius x) (hy : x.2 ≠ 0) (hK : Real.log (radius x) ∉ K)
    (hT : polarAngle x ∉ T) : ContDiffAt ℝ 2 (baseStream l) x := by
  have hr0 : 0 < radius x := lt_trans one_pos hr
  obtain ⟨hlo, hhi⟩ := abs_x1_lt_radius hy
  have hq1 : x.1 / radius x < 1 := (div_lt_one hr0).2 hhi
  have hq0 : -1 < x.1 / radius x := by rw [lt_div_iff₀ hr0]; linarith
  have hrad : ContDiffAt ℝ 2 radius x := by
    have hs : x.1 ^ 2 + x.2 ^ 2 ≠ 0 := (Real.sqrt_pos.1 hr0).ne'
    exact ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hs
  have hpol : ContDiffAt ℝ 2 polarAngle x :=
    (Real.contDiffAt_arccos hq0.ne' hq1.ne).comp x (contDiffAt_fst.div hrad hr0.ne')
  have hΦ : ContDiffAt ℝ 2 (fun y : Point => (Real.log (radius y), polarAngle y)) x :=
    (hrad.log hr0.ne').prodMk hpol
  have hstrip : (Real.log (radius x), polarAngle x) ∈ strip :=
    ⟨Real.log_pos hr, Real.arccos_pos.2 hq1, Real.arccos_lt_pi.2 hq0⟩
  have hpm := hKT _ hstrip hK hT
  set σ : ℝ := if x.2 < 0 then -1 else 1 with hσdef
  have hsgn : ∀ᶠ y in 𝓝 x, (y.2 < 0 ↔ x.2 < 0) := by
    rcases lt_or_gt_of_ne hy with h | h
    · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with y hy'
      exact ⟨fun _ => h, fun _ => hy'⟩
    · filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with y hy'
      exact ⟨fun h' => absurd h' (not_lt.2 hy'.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  have hloc : baseStream l =ᶠ[𝓝 x] fun y => y.2 + σ * pm l (Real.log (radius y), polarAngle y) := by
    filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds hr), hsgn] with y h1 h2
    have h1' : ¬ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ 1 := not_le.2 h1
    unfold baseStream
    simp only [h1', ↓reduceIte]
    by_cases hx2 : x.2 < 0
    · have hy2 : y.2 < 0 := h2.2 hx2
      simp only [hσdef, if_pos hx2, if_pos hy2, pm, polarAngle, radius]
      ring
    · have hy2 : ¬ y.2 < 0 := fun h => hx2 (h2.1 h)
      simp only [hσdef, if_neg hx2, if_neg hy2, pm, polarAngle, radius]
      ring
  exact (contDiffAt_snd.add (contDiffAt_const.mul (hpm.comp x hΦ))).congr_of_eventuallyEq hloc

end ConvPt
end Karman.Wake

#print axioms Karman.Wake.ConvPt.baseLap_jet
#print axioms Karman.Wake.ConvPt.contDiffAt_baseStream
