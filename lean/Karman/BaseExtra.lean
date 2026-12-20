import Karman.BaseHoloExt
import Karman.TrialStream

/-!
# The base change beyond its linear term: the (b) premise and the second-order Schwarz gain

`notes/lean/baserem-plan.md`. The verified program bounds, on every base cell of the trial supports, λ_c times the
Euclidean norm of the parameter-degree-≥2 part of the base velocity change on the disc |h| ≤ .04
(`rigour/verified/base/far.hpp:95–108`, `Change::tail`, from `base.cpp`; `sharp.py:23,26`: .0000143496; paper
Computation `extra`; ledger: base.md "Parameter factor in §14", S4). That is `BaseExtraCertified`.
Both lower Taylor degrees of the remainder vanish, so on a smaller disc it gains the square of the radius ratio
(`schwarz2`, maximum modulus applied to the second divided difference): `baseExtra_gain`.
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology

/-! ## Second-order Schwarz lemma -/

/-- The second divided difference: for w ≠ c, `dslope (dslope f c) c w = (f w − f c − (w − c) f′(c)) / (w − c)²`. -/
lemma dslope_dslope_eq {f : ℂ → ℂ} {c w : ℂ} (hw : w ≠ c) :
    dslope (dslope f c) c w = (f w - f c - (w - c) * deriv f c) / (w - c) ^ 2 := by
  have hwc : w - c ≠ 0 := sub_ne_zero.2 hw
  rw [dslope_of_ne _ hw, slope_def_field, dslope_of_ne _ hw, dslope_same, slope_def_field]
  field_simp

/-- **Second-order Schwarz lemma.** If f is holomorphic on |w − c| < R and its remainder after the linear term is
at most K on |w − c| ≤ ρ < R, then on that disc the remainder is at most K (|z − c|/ρ)². -/
theorem schwarz2 {f : ℂ → ℂ} {c : ℂ} {R ρ K : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hK : ∀ w ∈ sphere c ρ, ‖f w - f c - (w - c) * deriv f c‖ ≤ K) {z : ℂ} (hz : z ∈ closedBall c ρ) :
    ‖f z - f c - (z - c) * deriv f c‖ ≤ K * (‖z - c‖ / ρ) ^ 2 := by
  have hc : ball c R ∈ 𝓝 c := ball_mem_nhds c (hρ.trans hρR)
  have hg : DifferentiableOn ℂ (dslope (dslope f c) c) (ball c R) :=
    (Complex.differentiableOn_dslope hc).2 ((Complex.differentiableOn_dslope hc).2 hf)
  have hcl : DiffContOnCl ℂ (dslope (dslope f c) c) (ball c ρ) := by
    refine DifferentiableOn.diffContOnCl (hg.mono ?_)
    rw [closure_ball c hρ.ne']
    exact closedBall_subset_ball hρR
  have hfr : ∀ w ∈ frontier (ball c ρ), ‖dslope (dslope f c) c w‖ ≤ K / ρ ^ 2 := by
    intro w hw
    rw [frontier_ball c hρ.ne'] at hw
    have hwd : ‖w - c‖ = ρ := by rw [← dist_eq_norm]; exact hw
    have hwc : w ≠ c := by
      intro h; rw [h, sub_self, norm_zero] at hwd; exact hρ.ne' hwd.symm
    rw [dslope_dslope_eq hwc, norm_div, norm_pow, hwd]
    exact div_le_div_of_nonneg_right (hK w hw) (by positivity)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl hfr
    (by rw [closure_ball c hρ.ne']; exact hz)
  by_cases hzc : z = c
  · subst hzc
    simp
  · have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
    rw [dslope_dslope_eq hzc, norm_div, norm_pow] at hmax
    have hpos : 0 < ‖z - c‖ ^ 2 := by positivity
    rw [div_le_iff₀ hpos] at hmax
    calc ‖f z - f c - (z - c) * deriv f c‖ ≤ K / ρ ^ 2 * ‖z - c‖ ^ 2 := hmax
      _ = K * (‖z - c‖ / ρ) ^ 2 := by rw [div_pow]; ring

/-! ## The base remainder and the (b) premise -/

/-- β_w(x) = C(w)(x) − C(λ_c)(x) − (w − λ_c) ∂_z C(λ_c)(x): the base velocity change beyond its linear term. -/
def baseBeta (w : ℂ) (x : Point) (k : Idx) : ℂ :=
  Base.baseFlowC w x k - Base.baseFlowC (LC : ℂ) x k -
    (w - LC) * deriv (fun z => Base.baseFlowC z x k) (LC : ℂ)

/-- Euclidean norm of a complex 2-vector. -/
def vnorm (v : Idx → ℂ) : ℝ := Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)

/-- **(b) premise, ledger S4.** On the trial supports (x ∈ Ω, |x| < e^{ξL}) and for |w − λ_c| ≤ .04,
λ_c ‖β_w(x)‖₂ ≤ .0000143496: `far.hpp` `Change::tail` (per cell, λ_c × Euclidean norm of the degree-≥2 part of
the velocity change on |h| ≤ .04, remainder included) through `base.cpp`, then `sharp.py:23,26`
(.000014371·469.3/470 < .0000143496), at karman fb00dd7. -/
def BaseExtraCertified : Prop :=
  ∀ᵐ x ∂(volume : Measure Point), x ∈ Ω → radius x < Real.exp TrialStream.ξL →
    ∀ w ∈ closedBall (LC : ℂ) 0.04, LC * vnorm (baseBeta w x) ≤ 0.0000143496

lemma vnorm_nonneg (v : Idx → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_sq (v : Idx → ℂ) : vnorm v ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Cauchy–Schwarz for the pairing Σ conj(a_k) b_k of two complex 2-vectors. -/
lemma norm_pair_le (a b : Idx → ℂ) :
    ‖(starRingEnd ℂ) (a 0) * b 0 + (starRingEnd ℂ) (a 1) * b 1‖ ≤ vnorm a * vnorm b := by
  have h1 : ‖(starRingEnd ℂ) (a 0) * b 0 + (starRingEnd ℂ) (a 1) * b 1‖ ≤ ‖a 0‖ * ‖b 0‖ + ‖a 1‖ * ‖b 1‖ := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_conj, le_refl]
  refine h1.trans ?_
  have ha := vnorm_nonneg a
  have hb := vnorm_nonneg b
  have hsq : (‖a 0‖ * ‖b 0‖ + ‖a 1‖ * ‖b 1‖) ^ 2 ≤ (vnorm a * vnorm b) ^ 2 := by
    rw [mul_pow, vnorm_sq, vnorm_sq]
    nlinarith [sq_nonneg (‖a 0‖ * ‖b 1‖ - ‖a 1‖ * ‖b 0‖)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ha hb) hsq

/-- **The Schwarz gain on the base remainder.** From `BaseExtraCertified`: on the trial supports and for
|z − λ_c| ≤ .04, λ_c ‖β_z(x)‖₂ ≤ .0000143496 (|z − λ_c|/.04)². -/
theorem baseExtra_gain (h : BaseExtraCertified) :
    ∀ᵐ x ∂(volume : Measure Point), x ∈ Ω → radius x < Real.exp TrialStream.ξL →
      ∀ z ∈ closedBall (LC : ℂ) 0.04,
        LC * vnorm (baseBeta z x) ≤ 0.0000143496 * (‖z - LC‖ / 0.04) ^ 2 := by
  obtain ⟨M, hM⟩ := baseHolo (l := LC) (R := 1) one_pos (by norm_num [LC])
  filter_upwards [h, hM] with x hx hH hΩ hr z hz
  have hLC : (0 : ℝ) < LC := by norm_num [LC]
  have hK := hx hΩ hr
  -- the scalar function w ↦ Σ conj(β_z k) C(w)(x)_k
  set a : Idx → ℂ := baseBeta z x with ha
  set F : ℂ → ℂ := fun w => (starRingEnd ℂ) (a 0) * Base.baseFlowC w x 0 +
    (starRingEnd ℂ) (a 1) * Base.baseFlowC w x 1 with hF
  have hd : ∀ k, DifferentiableOn ℂ (fun w => Base.baseFlowC w x k) (ball (LC : ℂ) 1) := fun k => (hH k).1
  have hFd : DifferentiableOn ℂ F (ball (LC : ℂ) 1) :=
    ((hd 0).const_mul _).add ((hd 1).const_mul _)
  have hda : ∀ k, HasDerivAt (fun w => Base.baseFlowC w x k)
      (deriv (fun w => Base.baseFlowC w x k) (LC : ℂ)) (LC : ℂ) := fun k =>
    ((hd k).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hFderiv : deriv F (LC : ℂ) = (starRingEnd ℂ) (a 0) * deriv (fun w => Base.baseFlowC w x 0) (LC : ℂ) +
      (starRingEnd ℂ) (a 1) * deriv (fun w => Base.baseFlowC w x 1) (LC : ℂ) :=
    (((hda 0).const_mul _).add ((hda 1).const_mul _)).deriv
  have hrem : ∀ w, F w - F LC - (w - LC) * deriv F LC =
      (starRingEnd ℂ) (a 0) * baseBeta w x 0 + (starRingEnd ℂ) (a 1) * baseBeta w x 1 := fun w => by
    rw [hFderiv]; simp only [hF, baseBeta]; ring
  have hS := schwarz2 (f := F) (c := LC) (R := 1) (ρ := 0.04) (K := vnorm a * (0.0000143496 / LC))
    (by norm_num) (by norm_num) hFd (fun w hw => by
      rw [hrem]
      refine (norm_pair_le a (baseBeta w x)).trans (mul_le_mul_of_nonneg_left ?_ (vnorm_nonneg a))
      rw [le_div_iff₀ hLC, mul_comm]
      exact hK w (sphere_subset_closedBall hw)) hz
  rw [hrem] at hS
  have hself : (starRingEnd ℂ) (a 0) * a 0 + (starRingEnd ℂ) (a 1) * a 1 = ((vnorm a ^ 2 : ℝ) : ℂ) := by
    rw [vnorm_sq]
    simp only [Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow]
  rw [hself, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hS
  -- divide by ‖a‖
  rcases (vnorm_nonneg a).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  · have : vnorm a ≤ 0.0000143496 / LC * (‖z - LC‖ / 0.04) ^ 2 := by
      have h2 : vnorm a * vnorm a ≤ vnorm a * (0.0000143496 / LC * (‖z - LC‖ / 0.04) ^ 2) := by
        calc vnorm a * vnorm a = vnorm a ^ 2 := by ring
          _ ≤ _ := hS
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hpos
    calc LC * vnorm a ≤ LC * (0.0000143496 / LC * (‖z - LC‖ / 0.04) ^ 2) :=
          mul_le_mul_of_nonneg_left this hLC.le
      _ = 0.0000143496 * (‖z - LC‖ / 0.04) ^ 2 := by field_simp

end Karman.Wake
