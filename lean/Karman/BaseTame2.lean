import Karman.StressL2

/-! # The base Laplacian field `f₄ = e^{−2ξ}(Ψ_ξξ + Ψ_θθ)` is `Loc` (`Base.loc_four`)

`progField 4` is `e^{−2ξ}` times `baseLap LC`, the sum of the iterated `deriv`s of the base stream
Ψ = e^ξ sin θ + p, p = `Base.matched LC` (`baseFlat_eq`).

* `baseLap_eq`: where p is C² (`ContDiffAt ℝ 2`) on the open strip, `baseLap l ξ θ = D²p(e₁,e₁) + D²p(e₂,e₂)`.
* `loc_four_of_tame2`: `MatchedTame2 LC → Loc (progField 4)` (measurability from `measurable_fderiv`, no
  difference quotients).
* A second-order calculus `Tame2 R` (C² off finitely many lines ξ = c, θ = c of the strip, derivatives of
  order ≤ 2 bounded for ξ ≤ R): `add`, `sub`, `const_mul`, `mul`, `pow`, `sum`, `congr`, `comp` (chain rule
  with a one-variable C² function), radial and angular one-variable leaves (`pw_fst`, `pw_snd`,
  `pw2_of_local`, `LocC2`), and `Tame2.of_contDiff` (globally C² ⇒ `Tame2 R`, by compactness of
  [0, R] × [0, π]).
* Leaves: the B-spline bases are piecewise polynomial (`locC2_basis`), so `interior_tame2`; `rise lo hi` is
  C² for lo < hi (`contDiff_rise`, via `rise = z₊³(10 − 15z + 6z²) − (z − 1)₊³(6z² + 3z + 1)`); `erf` is C²
  (`contDiff_erf`); the exterior stream is globally C² on the plane (`contDiff_exterior`).
* `matchedTame2 l : MatchedTame2 l` for every l, and `loc_four : Loc (progField 4)`.
-/

noncomputable section
namespace Karman.Wake.Stress
open MeasureTheory Set Filter Real Karman.Wake.BaseBound
open scoped Topology

/-- The second-order input: off finitely many lines of the open strip, the matched perturbation stream
`pm l` is C², with its second derivative bounded on the part ξ ≤ ξL (proved: `Base.matchedTame2`). -/
def MatchedTame2 (l : ℝ) : Prop :=
  ∃ K T : Finset ℝ, ∃ C : ℝ, ∀ q ∈ strip, q.1 ∉ K → q.2 ∉ T →
    ContDiffAt ℝ 2 (pm l) q ∧ (q.1 ≤ TrialStream.ξL → ‖fderiv ℝ (fderiv ℝ (pm l)) q‖ ≤ C)

/-- Near a point of the open strip where `pm l` is C², `pm l` is differentiable and in the strip. -/
lemma eventually_strip_diff (l : ℝ) {q : ℝ × ℝ} (hq : q ∈ strip) (h2 : ContDiffAt ℝ 2 (pm l) q) :
    ∀ᶠ y in 𝓝 q, y ∈ strip ∧ DifferentiableAt ℝ (pm l) y := by
  filter_upwards [isOpen_strip.mem_nhds hq, h2.eventually (by simp)] with y hy hc
  exact ⟨hy, hc.differentiableAt (by norm_num)⟩

lemma hasFDerivAt_fderiv_pm (l : ℝ) {q : ℝ × ℝ} (h2 : ContDiffAt ℝ 2 (pm l) q) :
    HasFDerivAt (fderiv ℝ (pm l)) (fderiv ℝ (fderiv ℝ (pm l)) q) q :=
  ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

theorem baseXi_deriv_eq (l : ℝ) {ξ θ : ℝ} (hq : (ξ, θ) ∈ strip) (h2 : ContDiffAt ℝ 2 (pm l) (ξ, θ)) :
    deriv (fun s => baseXi l s θ) ξ =
      exp ξ * sin θ + fderiv ℝ (fderiv ℝ (pm l)) (ξ, θ) ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
  have hline : HasDerivAt (fun s : ℝ => (s, θ)) ((1 : ℝ), (0 : ℝ)) ξ :=
    (hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ θ)
  have hD : HasDerivAt (fun s => fderiv ℝ (pm l) (s, θ))
      (fderiv ℝ (fderiv ℝ (pm l)) (ξ, θ) ((1 : ℝ), (0 : ℝ))) ξ :=
    (hasFDerivAt_fderiv_pm l h2).comp_hasDerivAt ξ hline
  have hA : HasDerivAt (fun s => fderiv ℝ (pm l) (s, θ) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ (pm l)) (ξ, θ) ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ))) ξ := by
    have := hD.clm_apply (hasDerivAt_const ξ ((1 : ℝ), (0 : ℝ)))
    simpa using this
  have hE : HasDerivAt (fun s => exp s * sin θ) (exp ξ * sin θ) ξ := (hasDerivAt_exp ξ).mul_const _
  have hev : ∀ᶠ s in 𝓝 ξ, (s, θ) ∈ strip ∧ DifferentiableAt ℝ (pm l) (s, θ) :=
    hline.continuousAt.tendsto.eventually (eventually_strip_diff l hq h2)
  have hloc : (fun s => baseXi l s θ) =ᶠ[𝓝 ξ]
      fun s => exp s * sin θ + fderiv ℝ (pm l) (s, θ) ((1 : ℝ), (0 : ℝ)) := by
    filter_upwards [hev] with s ⟨hs, hd⟩
    exact baseXi_eq l hs hd
  exact ((hE.add hA).congr_of_eventuallyEq hloc).deriv

theorem baseTh_deriv_eq (l : ℝ) {ξ θ : ℝ} (hq : (ξ, θ) ∈ strip) (h2 : ContDiffAt ℝ 2 (pm l) (ξ, θ)) :
    deriv (fun t => baseTh l ξ t) θ =
      -(exp ξ * sin θ) + fderiv ℝ (fderiv ℝ (pm l)) (ξ, θ) ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
  have hline : HasDerivAt (fun t : ℝ => (ξ, t)) ((0 : ℝ), (1 : ℝ)) θ :=
    (hasDerivAt_const θ ξ).prodMk (hasDerivAt_id θ)
  have hD : HasDerivAt (fun t => fderiv ℝ (pm l) (ξ, t))
      (fderiv ℝ (fderiv ℝ (pm l)) (ξ, θ) ((0 : ℝ), (1 : ℝ))) θ :=
    (hasFDerivAt_fderiv_pm l h2).comp_hasDerivAt θ hline
  have hA : HasDerivAt (fun t => fderiv ℝ (pm l) (ξ, t) ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ (pm l)) (ξ, θ) ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ))) θ := by
    have := hD.clm_apply (hasDerivAt_const θ ((0 : ℝ), (1 : ℝ)))
    simpa using this
  have hE : HasDerivAt (fun t => exp ξ * cos t) (-(exp ξ * sin θ)) θ := by
    have := (hasDerivAt_cos θ).const_mul (exp ξ)
    simpa [mul_neg] using this
  have hev : ∀ᶠ t in 𝓝 θ, (ξ, t) ∈ strip ∧ DifferentiableAt ℝ (pm l) (ξ, t) :=
    hline.continuousAt.tendsto.eventually (eventually_strip_diff l hq h2)
  have hloc : (fun t => baseTh l ξ t) =ᶠ[𝓝 θ]
      fun t => exp ξ * cos t + fderiv ℝ (pm l) (ξ, t) ((0 : ℝ), (1 : ℝ)) := by
    filter_upwards [hev] with t ⟨ht, hd⟩
    exact baseTh_eq l ht hd
  exact ((hE.add hA).congr_of_eventuallyEq hloc).deriv

/-- Where `pm l` is C²: Ψ_ξξ + Ψ_θθ = D²p(e₁, e₁) + D²p(e₂, e₂). -/
theorem baseLap_eq (l : ℝ) {ξ θ : ℝ} (hq : (ξ, θ) ∈ strip) (h2 : ContDiffAt ℝ 2 (pm l) (ξ, θ)) :
    baseLap l ξ θ =
      fderiv ℝ (fderiv ℝ (pm l)) (ξ, θ) ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) +
        fderiv ℝ (fderiv ℝ (pm l)) (ξ, θ) ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
  rw [baseLap, baseXi_deriv_eq l hq h2, baseTh_deriv_eq l hq h2]
  ring

/-- The cell formula for `f₄`, as a function on the plane. -/
def lapCell (l : ℝ) (p : ℝ × ℝ) : ℝ :=
  exp (-2 * p.1) *
    (fderiv ℝ (fderiv ℝ (pm l)) p ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) +
      fderiv ℝ (fderiv ℝ (pm l)) p ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)))

lemma measurable_lapCell (l : ℝ) : Measurable (lapCell l) := by
  have hD : ∀ v : ℝ × ℝ, Measurable (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ (pm l)) p v v) := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
      (measurable_fderiv_apply_const ℝ (fderiv ℝ (pm l)) v)
  exact (measurable_exp.comp (measurable_const.mul measurable_fst)).mul ((hD _).add (hD _))

lemma progField_four (ξ θ : ℝ) : progField 4 ξ θ = ((exp (-2 * ξ) * baseLap LC ξ θ : ℝ) : ℂ) := by
  simp [progField, baseFieldAt]

/-- **`f₄` is `Loc`, given the second-order bound `MatchedTame2 LC`.** -/
theorem loc_four_of_tame2 (h : MatchedTame2 LC) : Loc (progField 4) := by
  obtain ⟨K, T, C, hC⟩ := h
  have hae : ∀ᵐ p ∂(volume.restrict strip), p ∈ strip ∧ p.1 ∉ K ∧ p.2 ∉ T := by
    rw [ae_restrict_iff' isOpen_strip.measurableSet]
    filter_upwards [ae_off_seams K T] with p hp hps
    exact ⟨hps, hp⟩
  have hcell : ∀ p : ℝ × ℝ, p ∈ strip → p.1 ∉ K → p.2 ∉ T →
      progField 4 p.1 p.2 = ((lapCell LC p : ℝ) : ℂ) := fun p hp h1 h2 => by
    have hp' : (p.1, p.2) ∈ strip := hp
    rw [progField_four, baseLap_eq LC hp' (hC p hp h1 h2).1]
    rfl
  refine ⟨?_, ⟨2 * C, ?_⟩⟩
  · rw [restrict_stripS]
    refine (Complex.measurable_ofReal.comp (measurable_lapCell LC)).aestronglyMeasurable.congr ?_
    filter_upwards [hae] with p ⟨hp, h1, h2⟩
    exact (hcell p hp h1 h2).symm
  · rw [restrict_stripS]
    filter_upwards [hae] with p ⟨hp, h1, h2⟩ hL
    obtain ⟨-, hB⟩ := hC p hp h1 h2
    have hB := hB hL
    rw [hcell p hp h1 h2, Complex.norm_real, Real.norm_eq_abs, lapCell, abs_mul,
      abs_of_pos (exp_pos _)]
    set D := fderiv ℝ (fderiv ℝ (pm LC)) p
    have hv : ∀ v : ℝ × ℝ, ‖v‖ = 1 → |D v v| ≤ C := fun v hv => by
      have := D.le_opNorm₂ v v
      rw [hv, mul_one, mul_one, Real.norm_eq_abs] at this
      exact this.trans hB
    have hsum := (abs_add_le _ _).trans (add_le_add (hv _ norm_e1) (hv _ norm_e2))
    have he : exp (-2 * p.1) ≤ 1 := exp_le_one_iff.2 (by linarith [hp.1])
    have h0 : 0 ≤ |D ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) + D ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ))| :=
      abs_nonneg _
    nlinarith [exp_pos (-2 * p.1)]

/-! ## Round 2: a second-order `Tame` calculus, bounded on ξ ≤ R -/

/-- Off finitely many lines ξ ∈ K, θ ∈ T of the open strip, f is C², and for ξ ≤ R its value, first and
second derivatives (`iteratedFDeriv` of order n ≤ 2) are bounded by C. -/
def Tame2 (R : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ K T : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ strip, q.1 ∉ K → q.2 ∉ T →
    ContDiffAt ℝ 2 f q ∧ (q.1 ≤ R → ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n f q‖ ≤ C)

lemma norm_fderiv_fderiv_eq (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    ‖fderiv ℝ (fderiv ℝ f) q‖ = ‖iteratedFDeriv ℝ 2 f q‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

/-- `Tame2 ξL` for the matched stream is the open input of `loc_four_of_tame2`. -/
theorem matchedTame2_of_tame2 (l : ℝ) (h : Tame2 TrialStream.ξL (pm l)) : MatchedTame2 l := by
  obtain ⟨K, T, C, -, h⟩ := h
  refine ⟨K, T, C, fun q hq h1 h2 => ⟨(h q hq h1 h2).1, fun hL => ?_⟩⟩
  rw [norm_fderiv_fderiv_eq]
  exact (h q hq h1 h2).2 hL 2 le_rfl

lemma contDiffAt_le {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : ContDiffAt ℝ 2 f q) {n : ℕ} (hn : n ≤ 2) :
    ContDiffAt ℝ n f q :=
  h.of_le (by exact_mod_cast hn)

namespace Tame2

lemma congr {R : ℝ} {f g : ℝ × ℝ → ℝ} (hfg : ∀ q ∈ strip, f q = g q) (h : Tame2 R f) : Tame2 R g := by
  obtain ⟨K, T, C, hC, h⟩ := h
  refine ⟨K, T, C, hC, fun q hq h1 h2 => ?_⟩
  obtain ⟨hd, hb⟩ := h q hq h1 h2
  have he : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (isOpen_strip.mem_nhds hq) hfg
  refine ⟨hd.congr_of_eventuallyEq he.symm, fun hL n hn => ?_⟩
  rw [← (he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hb hL n hn

lemma add {R : ℝ} {f g : ℝ × ℝ → ℝ} (hf : Tame2 R f) (hg : Tame2 R g) :
    Tame2 R (fun q => f q + g q) := by
  obtain ⟨K1, T1, C1, hC1, hf⟩ := hf
  obtain ⟨K2, T2, C2, hC2, hg⟩ := hg
  refine ⟨K1 ∪ K2, T1 ∪ T2, C1 + C2, by positivity, fun q hq h1 h2 => ?_⟩
  obtain ⟨df, bf⟩ := hf q hq (fun h => h1 (Finset.mem_union_left _ h))
    (fun h => h2 (Finset.mem_union_left _ h))
  obtain ⟨dg, bg⟩ := hg q hq (fun h => h1 (Finset.mem_union_right _ h))
    (fun h => h2 (Finset.mem_union_right _ h))
  have e : (fun q => f q + g q) = f + g := rfl
  refine ⟨df.add dg, fun hL n hn => ?_⟩
  rw [e, iteratedFDeriv_add_apply (contDiffAt_le df hn) (contDiffAt_le dg hn)]
  exact (norm_add_le _ _).trans (add_le_add (bf hL n hn) (bg hL n hn))

lemma const_mul {R : ℝ} {f : ℝ × ℝ → ℝ} (c : ℝ) (hf : Tame2 R f) : Tame2 R (fun q => c * f q) := by
  obtain ⟨K, T, C, hC, hf⟩ := hf
  refine ⟨K, T, |c| * C, by positivity, fun q hq h1 h2 => ?_⟩
  obtain ⟨df, bf⟩ := hf q hq h1 h2
  have e : (fun q => c * f q) = c • f := rfl
  refine ⟨contDiffAt_const.mul df, fun hL n hn => ?_⟩
  rw [e, iteratedFDeriv_const_smul_apply (contDiffAt_le df hn), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (bf hL n hn) (abs_nonneg c)

lemma neg {R : ℝ} {f : ℝ × ℝ → ℝ} (hf : Tame2 R f) : Tame2 R (fun q => -f q) :=
  (hf.const_mul (-1)).congr fun q _ => by ring

lemma sub {R : ℝ} {f g : ℝ × ℝ → ℝ} (hf : Tame2 R f) (hg : Tame2 R g) :
    Tame2 R (fun q => f q - g q) :=
  (hf.add hg.neg).congr fun q _ => by ring

lemma const (R c : ℝ) : Tame2 R (fun _ : ℝ × ℝ => c) := by
  refine ⟨∅, ∅, |c|, abs_nonneg c, fun q _ _ _ => ⟨contDiffAt_const, fun _ n _ => ?_⟩⟩
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
    exact abs_nonneg c

lemma zero (R : ℝ) : Tame2 R (fun _ : ℝ × ℝ => (0 : ℝ)) := const R 0

/-- The product rule for `iteratedFDeriv` at a point where both factors are C². -/
lemma norm_iteratedFDeriv_mul_le_at {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q)
    (hg : ContDiffAt ℝ 2 g q) {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) q‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ * ‖iteratedFDeriv ℝ (n - i) g q‖ := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.eventually (by simp)).and (hg.eventually (by simp)))
  set s := Metric.ball q ε
  have hs : IsOpen s := Metric.isOpen_ball
  have hq : q ∈ s := Metric.mem_ball_self hε
  have hfs : ContDiffOn ℝ 2 f s := fun y hy => (hb y hy).1.contDiffWithinAt
  have hgs : ContDiffOn ℝ 2 g s := fun y hy => (hb y hy).2.contDiffWithinAt
  have key := norm_iteratedFDerivWithin_mul_le hfs hgs hs.uniqueDiffOn hq (by exact_mod_cast hn)
  have e : ∀ (k : ℕ) (h : ℝ × ℝ → ℝ), iteratedFDerivWithin ℝ k h s q = iteratedFDeriv ℝ k h q :=
    fun k h => iteratedFDerivWithin_of_isOpen k hs hq
  simp only [e] at key
  exact key

lemma mul {R : ℝ} {f g : ℝ × ℝ → ℝ} (hf : Tame2 R f) (hg : Tame2 R g) :
    Tame2 R (fun q => f q * g q) := by
  obtain ⟨K1, T1, C1, hC1, hf⟩ := hf
  obtain ⟨K2, T2, C2, hC2, hg⟩ := hg
  refine ⟨K1 ∪ K2, T1 ∪ T2, 4 * (C1 * C2), by positivity, fun q hq h1 h2 => ?_⟩
  obtain ⟨df, bf⟩ := hf q hq (fun h => h1 (Finset.mem_union_left _ h))
    (fun h => h2 (Finset.mem_union_left _ h))
  obtain ⟨dg, bg⟩ := hg q hq (fun h => h1 (Finset.mem_union_right _ h))
    (fun h => h2 (Finset.mem_union_right _ h))
  refine ⟨df.mul dg, fun hL n hn => ?_⟩
  calc ‖iteratedFDeriv ℝ n (fun y => f y * g y) q‖
      ≤ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ * ‖iteratedFDeriv ℝ (n - i) g q‖ :=
        norm_iteratedFDeriv_mul_le_at df dg hn
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C1 * C2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ 2 := by
          have := Finset.mem_range.1 hi; omega
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (bf hL i hi') (bg hL (n - i) (by omega)) (norm_nonneg _) hC1)
          (Nat.cast_nonneg _)
    _ = 2 ^ n * (C1 * C2) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 4 * (C1 * C2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
          _ = 4 := by norm_num

lemma pow {R : ℝ} {f : ℝ × ℝ → ℝ} (hf : Tame2 R f) (k : ℕ) : Tame2 R (fun q => f q ^ k) := by
  induction k with
  | zero => exact (const R 1).congr fun q _ => by simp
  | succ k ih => exact (ih.mul hf).congr fun q _ => by ring

lemma sum {ι : Type*} (s : Finset ι) {R : ℝ} {f : ι → ℝ × ℝ → ℝ} (h : ∀ i ∈ s, Tame2 R (f i)) :
    Tame2 R (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero R).congr fun q _ => by simp
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun q _ => by rw [Finset.sum_insert ha]

end Tame2

/-! ### One-variable leaves -/

/-- One-variable class: off a finite set of (0, ∞), F is C², with value and derivatives of order ≤ 2
bounded by C on (0, R]. -/
def Pw2 (R : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ K : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x ∉ K →
    ContDiffAt ℝ 2 F x ∧ (x ≤ R → ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n F x‖ ≤ C)

/-- Composition with a continuous linear map `L : ℝ × ℝ → ℝ` of norm ≤ 1, at a point where F is C². -/
lemma norm_iteratedFDeriv_comp_clm_le {F : ℝ → ℝ} (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) {q : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F (L q)) {n : ℕ} (hn : n ≤ 2) :
    ContDiffAt ℝ 2 (F ∘ L) q ∧ ‖iteratedFDeriv ℝ n (F ∘ L) q‖ ≤ ‖iteratedFDeriv ℝ n F (L q)‖ := by
  refine ⟨hF.comp q L.contDiff.contDiffAt, ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hF.eventually (by simp))
  set s := Metric.ball (L q) ε
  have hs : IsOpen s := Metric.isOpen_ball
  have hs' : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have hFs : ContDiffOn ℝ 2 F s := fun y hy => (hb y hy).contDiffWithinAt
  have hq : L q ∈ s := Metric.mem_ball_self hε
  have key := L.iteratedFDerivWithin_comp_right hFs hs.uniqueDiffOn hs'.uniqueDiffOn hq
    (i := n) (by exact_mod_cast hn)
  rw [iteratedFDerivWithin_of_isOpen n hs' (show q ∈ L ⁻¹' s from hq),
    iteratedFDerivWithin_of_isOpen n hs hq] at key
  rw [key]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin n, ‖L‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  calc ‖iteratedFDeriv ℝ n F (L q)‖ * ∏ _i : Fin n, ‖L‖
      ≤ ‖iteratedFDeriv ℝ n F (L q)‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := mul_one _

lemma Tame2.pw_fst {R : ℝ} {F : ℝ → ℝ} (hF : Pw2 R F) : Tame2 R (fun q : ℝ × ℝ => F q.1) := by
  obtain ⟨K, C, hC, h⟩ := hF
  refine ⟨K, ∅, C, hC, fun q hq hk _ => ?_⟩
  obtain ⟨d, b⟩ := h q.1 hq.1 hk
  have e : (fun q : ℝ × ℝ => F q.1) = F ∘ (ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl
  rw [e]
  refine ⟨(norm_iteratedFDeriv_comp_clm_le _ (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) d le_rfl).1,
    fun hL n hn => ?_⟩
  exact (norm_iteratedFDeriv_comp_clm_le _ (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) d hn).2.trans
    (b hL n hn)

lemma Tame2.pw_snd {R : ℝ} {F : ℝ → ℝ} (hF : ∃ K : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x < π →
    x ∉ K → ContDiffAt ℝ 2 F x ∧ ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n F x‖ ≤ C) :
    Tame2 R (fun q : ℝ × ℝ => F q.2) := by
  obtain ⟨K, C, hC, h⟩ := hF
  refine ⟨∅, K, C, hC, fun q hq _ hk => ?_⟩
  obtain ⟨d, b⟩ := h q.2 hq.2.1 hq.2.2 hk
  have e : (fun q : ℝ × ℝ => F q.2) = F ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl
  rw [e]
  refine ⟨(norm_iteratedFDeriv_comp_clm_le _ (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) d le_rfl).1,
    fun _ n hn => ?_⟩
  exact (norm_iteratedFDeriv_comp_clm_le _ (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) d hn).2.trans
    (b n hn)

/-- Chain rule: a one-variable F, C² with bounded derivatives of order ≤ 2 on [0, ∞), composed with a
nonnegative `Tame2` function. -/
lemma Tame2.comp {R : ℝ} {F : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hF : ∃ CF : ℝ, 0 ≤ CF ∧ ∀ x, 0 ≤ x → ContDiffAt ℝ 2 F x ∧
      ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n F x‖ ≤ CF)
    (hg : Tame2 R g) (hpos : ∀ q ∈ strip, 0 ≤ g q) : Tame2 R (fun q => F (g q)) := by
  obtain ⟨CF, hCF, hF⟩ := hF
  obtain ⟨K, T, C, hC, h⟩ := hg
  set D := max 1 C
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨K, T, 2 * CF * D ^ 2, by positivity, fun q hq h1 h2 => ?_⟩
  obtain ⟨dg, bg⟩ := h q hq h1 h2
  obtain ⟨dF, bF⟩ := hF (g q) (hpos q hq)
  have e : (fun q => F (g q)) = F ∘ g := rfl
  refine ⟨dF.comp q dg, fun hL n hn => ?_⟩
  obtain ⟨ε, hε, hbF⟩ := Metric.eventually_nhds_iff_ball.1 (dF.eventually (by simp))
  set t := Metric.ball (g q) ε
  have ht : IsOpen t := Metric.isOpen_ball
  have hgt : ∀ᶠ y in 𝓝 q, g y ∈ t :=
    dg.continuousAt.tendsto.eventually (ht.mem_nhds (Metric.mem_ball_self hε))
  obtain ⟨δ, hδ, hbg⟩ := Metric.eventually_nhds_iff_ball.1 (hgt.and (dg.eventually (by simp)))
  set s := Metric.ball q δ
  have hs : IsOpen s := Metric.isOpen_ball
  have hqs : q ∈ s := Metric.mem_ball_self hδ
  have hgq : g q ∈ t := Metric.mem_ball_self hε
  have hFt : ContDiffOn ℝ 2 F t := fun y hy => (hbF y hy).contDiffWithinAt
  have hgs : ContDiffOn ℝ 2 g s := fun y hy => (hbg y hy).2.contDiffWithinAt
  have hmap : MapsTo g s t := fun y hy => (hbg y hy).1
  have key := norm_iteratedFDerivWithin_comp_le hFt hgs (by exact_mod_cast hn) ht.uniqueDiffOn
    hs.uniqueDiffOn hmap hqs (C := CF) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i ht hgq]; exact bF i (hi.trans hn))
    (fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i hs hqs]
      exact (bg hL i (hi.trans hn)).trans ((le_max_right 1 C).trans (le_self_pow₀ hD1 (by omega))))
  rw [iteratedFDerivWithin_of_isOpen n hs hqs] at key
  rw [e]
  refine key.trans ?_
  have hfac : (n.factorial : ℝ) ≤ 2 := by
    interval_cases n <;> simp [Nat.factorial]
  have hpow : D ^ n ≤ D ^ 2 := pow_le_pow_right₀ hD1 hn
  have h0 : 0 ≤ D ^ n := by positivity
  calc (n.factorial : ℝ) * CF * D ^ n ≤ 2 * CF * D ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hCF) h0
    _ ≤ 2 * CF * D ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Finitely many C² one-variable functions have derivatives of order ≤ 2 bounded on a compact interval. -/
lemma bound_of_contDiff_family {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ) (hG : ∀ i, ContDiff ℝ 2 (G i))
    (a b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ Icc a b, ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n (G i) x‖ ≤ C := by
  have hb : ∀ i, ∃ M, ∀ x ∈ Icc a b, ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n (G i) x‖ ≤ M := by
    intro i
    have hc : ∀ n : ℕ, n ≤ 2 → Continuous (fun x => iteratedFDeriv ℝ n (G i) x) := fun n hn =>
      (hG i).continuous_iteratedFDeriv (by exact_mod_cast hn)
    have hsum : Continuous (fun x => ‖iteratedFDeriv ℝ 0 (G i) x‖ + ‖iteratedFDeriv ℝ 1 (G i) x‖ +
        ‖iteratedFDeriv ℝ 2 (G i) x‖) :=
      (((hc 0 (by norm_num)).norm).add (hc 1 (by norm_num)).norm).add (hc 2 le_rfl).norm
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsum.continuousOn
    refine ⟨M, fun x hx n hn => ?_⟩
    have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM x hx))
    have a0 := norm_nonneg (iteratedFDeriv ℝ 0 (G i) x)
    have a1 := norm_nonneg (iteratedFDeriv ℝ 1 (G i) x)
    have a2 := norm_nonneg (iteratedFDeriv ℝ 2 (G i) x)
    interval_cases n <;> linarith
  choose M hM using hb
  refine ⟨∑ i, |M i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i x hx n hn => ?_⟩
  exact (hM i x hx n hn).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))

/-- A one-variable function that near every point of (0, ∞) off a finite set agrees with one of finitely
many C² functions is `Pw2 R`. -/
lemma pw2_of_local {R : ℝ} {F : ℝ → ℝ} {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ)
    (hG : ∀ i, ContDiff ℝ 2 (G i)) (K : Finset ℝ)
    (hloc : ∀ x, 0 < x → x ∉ K → ∃ i, F =ᶠ[𝓝 x] G i) : Pw2 R F := by
  obtain ⟨C, hC, hb⟩ := bound_of_contDiff_family G hG 0 R
  refine ⟨K, C, hC, fun x hx hk => ?_⟩
  obtain ⟨i, hi⟩ := hloc x hx hk
  refine ⟨((hG i).contDiffAt).congr_of_eventuallyEq hi, fun hR n hn => ?_⟩
  rw [(hi.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hb i x ⟨hx.le, hR⟩ n hn

/-- The same on the angular side, (0, π). -/
lemma pwSnd_of_local {F : ℝ → ℝ} {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ)
    (hG : ∀ i, ContDiff ℝ 2 (G i)) (K : Finset ℝ)
    (hloc : ∀ x, 0 < x → x < π → x ∉ K → ∃ i, F =ᶠ[𝓝 x] G i) :
    ∃ K : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x < π → x ∉ K →
      ContDiffAt ℝ 2 F x ∧ ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n F x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := bound_of_contDiff_family G hG 0 π
  refine ⟨K, C, hC, fun x hx hπ hk => ?_⟩
  obtain ⟨i, hi⟩ := hloc x hx hπ hk
  refine ⟨((hG i).contDiffAt).congr_of_eventuallyEq hi, fun n hn => ?_⟩
  rw [(hi.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hb i x ⟨hx.le, hπ.le⟩ n hn

/-- A globally C² one-variable function, as a radial leaf. -/
lemma pw2_of_contDiff {R : ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) : Pw2 R F :=
  pw2_of_local (ι := Unit) (fun _ => F) (fun _ => hF) ∅ (fun _ _ _ => ⟨(), Filter.EventuallyEq.rfl⟩)

/-- `exp (c ξ)` is a radial leaf on ξ ≤ R. -/
lemma tame2_expFst (R c : ℝ) : Tame2 R (fun q : ℝ × ℝ => exp (c * q.1)) :=
  Tame2.pw_fst (F := fun x => exp (c * x)) (pw2_of_contDiff (contDiff_const.mul contDiff_id).exp)

/-- The blend `rise lo hi ξ` is a radial leaf off its two breakpoints. -/
lemma pw2_rise (R lo hi : ℝ) : Pw2 R (Base.rise lo hi) := by
  let G : Fin 3 → ℝ → ℝ := ![fun _ => 0, fun _ => 1, fun x =>
    10 * ((x - lo) / (hi - lo)) ^ 3 - 15 * ((x - lo) / (hi - lo)) ^ 4 + 6 * ((x - lo) / (hi - lo)) ^ 5]
  have hlin : ContDiff ℝ 2 (fun x : ℝ => (x - lo) / (hi - lo)) :=
    (contDiff_id.sub contDiff_const).div_const _
  refine pw2_of_local G (fun i => ?_) {lo, hi} (fun x _ hk => ?_)
  · fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact (((contDiff_const.mul (hlin.pow 3)).sub (contDiff_const.mul (hlin.pow 4))).add
        (contDiff_const.mul (hlin.pow 5)))
  · have h1 : x ≠ lo := fun h => hk (by simp [h])
    have h2 : x ≠ hi := fun h => hk (by simp [h])
    rcases lt_or_gt_of_ne h1 with hl | hl
    · refine ⟨0, ?_⟩
      filter_upwards [gt_mem_nhds hl] with y hy
      simp [Base.rise, hy.le, G]
    · rcases lt_or_gt_of_ne h2 with hh | hh
      · refine ⟨2, ?_⟩
        filter_upwards [lt_mem_nhds hl, gt_mem_nhds hh] with y hy1 hy2
        simp [Base.rise, not_le.2 hy1, not_le.2 hy2, G]
      · refine ⟨1, ?_⟩
        filter_upwards [lt_mem_nhds hl, lt_mem_nhds hh] with y hy1 hy2
        simp [Base.rise, not_le.2 hy1, hy2.le, G]

/-! ### Piecewise C² one-variable functions (the spline leaves) -/

/-- Off a finite set, F agrees near each point with one of finitely many C² functions. -/
def LocC2 (F : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : ι → ℝ → ℝ), (∀ i, ContDiff ℝ 2 (G i)) ∧
    ∃ K : Finset ℝ, ∀ x, x ∉ K → ∃ i, F =ᶠ[𝓝 x] G i

namespace LocC2

lemma congr {F G : ℝ → ℝ} (h : ∀ x, F x = G x) (hF : LocC2 F) : LocC2 G := by
  have : F = G := funext h
  exact this ▸ hF

lemma add {F G : ℝ → ℝ} (hF : LocC2 F) (hG : LocC2 G) : LocC2 (fun x => F x + G x) := by
  obtain ⟨ι, _, A, hA, K, hK⟩ := hF
  obtain ⟨κ, _, B, hB, L, hL⟩ := hG
  refine ⟨ι × κ, inferInstance, fun p x => A p.1 x + B p.2 x, fun p => (hA p.1).add (hB p.2),
    K ∪ L, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hK x (fun h => hx (Finset.mem_union_left _ h))
  obtain ⟨j, hj⟩ := hL x (fun h => hx (Finset.mem_union_right _ h))
  refine ⟨(i, j), ?_⟩
  filter_upwards [hi, hj] with y hy1 hy2
  simp only [hy1, hy2]

lemma const_mul {F : ℝ → ℝ} (c : ℝ) (hF : LocC2 F) : LocC2 (fun x => c * F x) := by
  obtain ⟨ι, _, A, hA, K, hK⟩ := hF
  refine ⟨ι, inferInstance, fun i x => c * A i x, fun i => contDiff_const.mul (hA i), K,
    fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hK x hx
  refine ⟨i, ?_⟩
  filter_upwards [hi] with y hy
  simp only [hy]

lemma sub {F G : ℝ → ℝ} (hF : LocC2 F) (hG : LocC2 G) : LocC2 (fun x => F x - G x) :=
  (hF.add (hG.const_mul (-1))).congr fun x => by ring

lemma affine_mul {F : ℝ → ℝ} (α β : ℝ) (hF : LocC2 F) : LocC2 (fun x => (α * x + β) * F x) := by
  obtain ⟨ι, _, A, hA, K, hK⟩ := hF
  refine ⟨ι, inferInstance, fun i x => (α * x + β) * A i x,
    fun i => ((contDiff_const.mul contDiff_id).add contDiff_const).mul (hA i), K, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hK x hx
  refine ⟨i, ?_⟩
  filter_upwards [hi] with y hy
  simp only [hy]

/-- An indicator-like step: locally constant off two points. -/
lemma step {F : ℝ → ℝ} (a b : ℝ) (h : ∀ x, x ≠ a → x ≠ b → ∃ c ∈ ({0, 1} : Set ℝ),
    F =ᶠ[𝓝 x] fun _ => c) : LocC2 F := by
  refine ⟨Bool, inferInstance, fun i _ => if i then 1 else 0, fun i => contDiff_const, {a, b},
    fun x hx => ?_⟩
  have h1 : x ≠ a := fun e => hx (by simp [e])
  have h2 : x ≠ b := fun e => hx (by simp [e])
  obtain ⟨c, hc, he⟩ := h x h1 h2
  rcases hc with rfl | rfl
  · exact ⟨false, by simpa using he⟩
  · exact ⟨true, by simpa using he⟩

end LocC2

lemma pw2_of_locC2 {R : ℝ} {F : ℝ → ℝ} (h : LocC2 F) : Pw2 R F := by
  obtain ⟨ι, _, G, hG, K, hK⟩ := h
  exact pw2_of_local G hG K fun x _ hx => hK x hx

lemma pwSnd_of_locC2 {F : ℝ → ℝ} (h : LocC2 F) :
    ∃ K : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x < π → x ∉ K →
      ContDiffAt ℝ 2 F x ∧ ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n F x‖ ≤ C := by
  obtain ⟨ι, _, G, hG, K, hK⟩ := h
  exact pwSnd_of_local G hG K fun x _ _ hx => hK x hx


/-- A globally C² function on the plane is `Tame2 R`: its derivatives are bounded on the compact
[0, R] × [0, π]. -/
lemma Tame2.of_contDiff {R : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Tame2 R f := by
  have hc : ∀ n : ℕ, n ≤ 2 → Continuous (fun x => iteratedFDeriv ℝ n f x) := fun n hn =>
    hf.continuous_iteratedFDeriv (by exact_mod_cast hn)
  have hsum : Continuous (fun x => ‖iteratedFDeriv ℝ 0 f x‖ + ‖iteratedFDeriv ℝ 1 f x‖ +
      ‖iteratedFDeriv ℝ 2 f x‖) :=
    (((hc 0 (by norm_num)).norm).add (hc 1 (by norm_num)).norm).add (hc 2 le_rfl).norm
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := π))).exists_bound_of_continuousOn hsum.continuousOn
  refine ⟨∅, ∅, |M|, abs_nonneg _, fun q hq _ _ => ⟨hf.contDiffAt, fun hR n hn => ?_⟩⟩
  have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    (hM q ⟨⟨hq.1.le, hR⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩))
  have a0 := norm_nonneg (iteratedFDeriv ℝ 0 f q)
  have a1 := norm_nonneg (iteratedFDeriv ℝ 1 f q)
  have a2 := norm_nonneg (iteratedFDeriv ℝ 2 f q)
  have aM := le_abs_self M
  interval_cases n <;> linarith

end Karman.Wake.Stress

namespace Karman.Wake.Base
open Real Filter Set Karman.Wake.BaseBound Karman.Wake.Stress
open scoped Topology
open private erf erfc elementary harmonic polynomialPacket adjusted raw amplitude phase
  from Karman.BaseExterior
open scoped ContDiff

lemma contDiff_erfInt : ContDiff ℝ 2 (fun u : ℝ => ∫ s in (0 : ℝ)..u, exp (-(s ^ 2))) := by
  have hd : deriv (fun u : ℝ => ∫ s in (0 : ℝ)..u, exp (-(s ^ 2))) = fun y => exp (-(y ^ 2)) :=
    funext fun y => (hasDerivAt_erfInt y).deriv
  have h : ContDiff ℝ ∞ (fun u : ℝ => ∫ s in (0 : ℝ)..u, exp (-(s ^ 2))) := by
    rw [contDiff_infty_iff_deriv, hd]
    exact ⟨fun y => (hasDerivAt_erfInt y).differentiableAt, ((contDiff_id.pow 2).neg).exp⟩
  have h2 := contDiff_infty.1 h 2
  exact_mod_cast h2

lemma contDiff_erf : ContDiff ℝ 2 erf := by
  have : erf = fun y => 2 / √π * (∫ s in (0 : ℝ)..y, exp (-(s ^ 2))) := rfl
  rw [this]
  exact contDiff_const.mul contDiff_erfInt

lemma harmonic_def (l ξ θ t : ℝ) : harmonic l ξ θ t =
    flux l * (1 - θ / π) / (2 * l) + t * (-amplitude l * √(π / 2) * Real.cos (θ / 2)) +
    ∑ j ∈ Finset.Ico (2 : ℕ) 7, t ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
      potential l j m * (Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ) / 2) * phase j *
        ((ξ : ℂ) + Complex.I * ((θ - π : ℝ) : ℂ)) ^ m).re := rfl

lemma contDiff_harmonic (l : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ => harmonic l q.1 q.2 (exp (-q.1 / 2))) := by
  have hre : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have hof : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hexp : ContDiff ℝ 2 Complex.exp := Complex.contDiff_exp
  have him : ContDiff ℝ 2 Complex.im := Complex.imCLM.contDiff
  simp only [harmonic_def]
  fun_prop

/-! ### `rise` is C² -/

lemma hasDerivAt_posPow (k : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => max u 0 ^ (k + 2)) ((k + 2 : ℝ) * max u 0 ^ (k + 1)) u := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have e : (fun u : ℝ => max u 0 ^ (k + 2)) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hu] with y hy
      simp [max_eq_right hy.le]
    rw [max_eq_right hu.le]
    simpa using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq e
  · subst hu
    have hL : HasDerivWithinAt (fun u : ℝ => max u 0 ^ (k + 2)) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun y hy => by
        simp [max_eq_right (show y ≤ 0 from hy)]) (by simp)
    have hR : HasDerivWithinAt (fun u : ℝ => max u 0 ^ (k + 2)) 0 (Ici 0) 0 := by
      have h := (hasDerivAt_pow (k + 2) (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
      refine (h.congr (fun y hy => by simp [max_eq_left (show 0 ≤ y from hy)]) (by simp)).congr_deriv
        (by simp)
    have := (hL.union hR)
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · have e : (fun u : ℝ => max u 0 ^ (k + 2)) =ᶠ[𝓝 u] fun y => y ^ (k + 2) := by
      filter_upwards [lt_mem_nhds hu] with y hy
      simp [max_eq_left hy.le]
    rw [max_eq_left hu.le]
    have h := (hasDerivAt_pow (k + 2) u).congr_of_eventuallyEq e
    refine h.congr_deriv ?_
    rw [show k + 2 - 1 = k + 1 by omega]
    push_cast; ring

lemma contDiff_posCube : ContDiff ℝ 2 (fun u : ℝ => max u 0 ^ 3) := by
  have d3 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => max u 0 ^ 3) (3 * max u 0 ^ 2) u := fun u => by
    have := hasDerivAt_posPow 1 u; norm_num at this; exact this
  have d2 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 3 * max u 0 ^ 2) (3 * (2 * max u 0)) u := fun u => by
    have := (hasDerivAt_posPow 0 u).const_mul (3 : ℝ); norm_num at this; exact this
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun u => (d3 u).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun u : ℝ => max u 0 ^ 3) = fun u => 3 * max u 0 ^ 2 from funext fun u => (d3 u).deriv]
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun u => (d2 u).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun u : ℝ => 3 * max u 0 ^ 2) = fun u => 3 * (2 * max u 0) from
    funext fun u => (d2 u).deriv]
  exact contDiff_zero.2 (continuous_const.mul (continuous_const.mul (continuous_id.max continuous_const)))

/-- `rise lo hi = z₊³ (10 − 15z + 6z²) − (z − 1)₊³ (6z² + 3z + 1)`, z = (x − lo)/(hi − lo). -/
lemma rise_eq_posCube {lo hi : ℝ} (h : lo < hi) (x : ℝ) :
    rise lo hi x = max ((x - lo) / (hi - lo)) 0 ^ 3 *
        (10 - 15 * ((x - lo) / (hi - lo)) + 6 * ((x - lo) / (hi - lo)) ^ 2) -
      max ((x - lo) / (hi - lo) - 1) 0 ^ 3 *
        (6 * ((x - lo) / (hi - lo)) ^ 2 + 3 * ((x - lo) / (hi - lo)) + 1) := by
  have hd : 0 < hi - lo := sub_pos.2 h
  set z := (x - lo) / (hi - lo) with hz
  by_cases h1 : x ≤ lo
  · have z0 : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [rise_low h1, max_eq_right z0, max_eq_right (by linarith)]; ring
  · by_cases h2 : hi ≤ x
    · have z1 : 1 ≤ z := by rw [hz, le_div_iff₀ hd]; linarith
      rw [rise_high (not_le.1 h1) h2, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · have z0 : 0 ≤ z := div_nonneg (by linarith) hd.le
      have z1 : z ≤ 1 := by rw [hz, div_le_iff₀ hd]; linarith
      rw [rise_mid (not_le.1 h1) (not_le.1 h2), max_eq_left z0, max_eq_right (by linarith), q5]; ring

/-- **`rise lo hi` is C²** for lo < hi. -/
theorem contDiff_rise {lo hi : ℝ} (h : lo < hi) : ContDiff ℝ 2 (rise lo hi) := by
  have hz : ContDiff ℝ 2 (fun x : ℝ => (x - lo) / (hi - lo)) := (contDiff_id.sub contDiff_const).div_const _
  have e : rise lo hi = fun x => max ((x - lo) / (hi - lo)) 0 ^ 3 *
        (10 - 15 * ((x - lo) / (hi - lo)) + 6 * ((x - lo) / (hi - lo)) ^ 2) -
      max ((x - lo) / (hi - lo) - 1) 0 ^ 3 *
        (6 * ((x - lo) / (hi - lo)) ^ 2 + 3 * ((x - lo) / (hi - lo)) + 1) :=
    funext (rise_eq_posCube h)
  rw [e]
  refine ((contDiff_posCube.comp hz).mul ?_).sub ((contDiff_posCube.comp (hz.sub contDiff_const)).mul ?_)
  · exact (contDiff_const.sub (contDiff_const.mul hz)).add (contDiff_const.mul (hz.pow 2))
  · exact ((contDiff_const.mul (hz.pow 2)).add (contDiff_const.mul hz)).add contDiff_const

/-- A constant 0/1 weight, to take constant `if`s out of `fun_prop`'s way. -/
def indW (P : Prop) [Decidable P] (a b : ℝ) : ℝ := if P then a else b

lemma ite_zero_left_eq (P : Prop) [Decidable P] (a : ℝ) :
    (if P then (0 : ℝ) else a) = indW P 0 1 * a := by
  unfold indW; split_ifs <;> simp

lemma ite_zero_right_eq (P : Prop) [Decidable P] (a : ℝ) :
    (if P then a else (0 : ℝ)) = indW P 1 0 * a := by
  unfold indW; split_ifs <;> simp

lemma contDiff_exterior (l : ℝ) : ContDiff ℝ 2 (fun q : ℝ × ℝ => exterior l q.1 q.2) := by
  have h1 := contDiff_rise (show (7 : ℝ) < 9 by norm_num)
  have h2 := contDiff_rise (show π / 4 < π / 2 by linarith [pi_pos])
  have h3 := contDiff_erf
  have hP : ∀ p : Polynomial ℝ, ContDiff ℝ 2 (fun x => p.eval x) := fun p => by
    have : (fun x => p.eval x) = fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i :=
      funext fun x => Polynomial.eval_eq_sum_range x
    rw [this]
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)
  have hH := contDiff_harmonic l
  simp only [exterior, elementary, polynomialPacket, adjusted, raw, erfc, ite_zero_left_eq,
    ite_zero_right_eq]
  fun_prop (disch := (intros; positivity))

end Karman.Wake.Base

namespace Karman.Wake.Base
open Real Filter Set Karman.Wake.BaseBound Karman.Wake.Stress
open scoped Topology
open private basis radialKnot reflectedKnot angularBasis from Karman.BaseFlow

lemma locC2_basis_zero (knot : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    LocC2 (fun x => basis knot (c * x) 0 i) := by
  refine LocC2.step (knot i / c) (knot (i + 1) / c) fun x hx1 hx2 => ?_
  have h1 : c * x ≠ knot i := fun h => hx1 (by field_simp; linarith)
  have h2 : c * x ≠ knot (i + 1) := fun h => hx2 (by field_simp; linarith)
  refine ⟨basis knot (c * x) 0 i, ?_, ?_⟩
  · rw [basis_zero]; split_ifs <;> simp
  · filter_upwards [eventually_le_iff_of_ne hc h1, eventually_lt_iff_of_ne hc h2] with y hy1 hy2
    simp only [basis_zero, hy1, hy2]

lemma locC2_basis (knot : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∀ i, LocC2 (fun x => basis knot (c * x) d i) := by
  induction d with
  | zero => exact locC2_basis_zero knot hc
  | succ d ih =>
    intro i
    refine ((ih i).affine_mul (c / (knot (i + d + 1) - knot i)) (-knot i / (knot (i + d + 1) - knot i))
      |>.add ((ih (i + 1)).affine_mul (-c / (knot (i + d + 2) - knot (i + 1)))
        (knot (i + d + 2) / (knot (i + d + 2) - knot (i + 1))))).congr fun x => ?_
    rw [basis_succ]
    ring

lemma locC2_radial (i : ℕ) : LocC2 (fun ξ => basis radialKnot ξ 12 i) :=
  (locC2_basis radialKnot one_pos 12 i).congr fun x => by rw [one_mul]

lemma locC2_angular (i j : ℕ) : LocC2 (fun θ => angularBasis i j θ) := by
  have hB : ∀ m, LocC2 (fun θ => basis (reflectedKnot i) (11 * θ / π) 12 m) := fun m =>
    (locC2_basis (reflectedKnot i) (by positivity : (0 : ℝ) < 11 / π) 12 m).congr fun x => by
      congr 1; ring
  unfold angularBasis
  dsimp only
  by_cases h1 : j < 6
  · simp only [h1, if_true]; exact (hB _).sub (hB _)
  · by_cases h2 : j < spans i - 6
    · simp only [h1, h2, if_true, if_false]; exact hB _
    · simp only [h1, h2, if_false]; exact (hB _).sub (hB _)

/-- **The interior spline stream is `Tame2 R`** for every R. -/
theorem interior_tame2 (R l : ℝ) : Tame2 R (fun q : ℝ × ℝ => interior l q.1 q.2) := by
  have hs : Tame2 R (fun q : ℝ × ℝ => ∑ i ∈ Finset.Ico (2 : ℕ) 186,
      basis radialKnot q.1 12 i * ∑ j ∈ Finset.range (spans i), folded l i j * angularBasis i j q.2) :=
    Tame2.sum _ fun i _ => (Tame2.pw_fst (pw2_of_locC2 (locC2_radial i))).mul
      (Tame2.sum _ fun j _ => (Tame2.pw_snd (pwSnd_of_locC2 (locC2_angular i j))).const_mul _)
  have hsin : Tame2 R (fun q : ℝ × ℝ => sin q.2) :=
    Tame2.pw_snd (pwSnd_of_local (ι := Unit) (fun _ => sin) (fun _ => contDiff_sin) ∅
      fun _ _ _ _ => ⟨(), Filter.EventuallyEq.rfl⟩)
  have hw : Tame2 R (fun q : ℝ × ℝ => (1 + 2 * q.1) * exp (-q.1) * sin q.2) :=
    (Tame2.pw_fst (F := fun x => (1 + 2 * x) * exp (-x))
      (pw2_of_contDiff ((contDiff_const.add (contDiff_const.mul contDiff_id)).mul
        contDiff_neg.exp))).mul hsin
  exact (hs.sub hw).congr fun q _ => rfl

/-- The blend `rise (bx 167) (bx 174) ξ` as a `Tame2` factor. -/
lemma blend_tame2 (R : ℝ) : Tame2 R (fun q : ℝ × ℝ => rise (bx 167) (bx 174) q.1) :=
  Tame2.pw_fst (pw2_rise R _ _)

/-- **Assembly**: given the exterior stream as `Tame2 ξL`, the matched stream is, hence `f₄` is `Loc`. -/
theorem matchedTame2_of_exterior (l : ℝ)
    (hext : Tame2 TrialStream.ξL (fun q : ℝ × ℝ => exterior l q.1 q.2)) : MatchedTame2 l := by
  have hχ := blend_tame2 TrialStream.ξL
  refine matchedTame2_of_tame2 l ?_
  exact ((((Tame2.const _ 1).sub hχ).mul (interior_tame2 _ l)).add (hχ.mul hext)).congr
    fun q _ => rfl

theorem loc_four_of_exterior (hext : Tame2 TrialStream.ξL (fun q : ℝ × ℝ => exterior LC q.1 q.2)) :
    Loc (progField 4) :=
  loc_four_of_tame2 (matchedTame2_of_exterior LC hext)

end Karman.Wake.Base


namespace Karman.Wake.Base
open Karman.Wake.Stress

/-- The matched stream satisfies the second-order bound, for every l. -/
theorem matchedTame2 (l : ℝ) : MatchedTame2 l :=
  matchedTame2_of_exterior l (Tame2.of_contDiff (contDiff_exterior l))

/-- **f₄ is `Loc`**, with no hypothesis left. -/
theorem loc_four : Loc (progField 4) :=
  loc_four_of_tame2 (matchedTame2 LC)

/-- What remains of `BaseLocOpen` once f₄ is done: the λ-derivative fields m ∈ {7, 8, 9, 10, 11}. -/
def BaseLocOpenLam : Prop := ∀ m ∈ ({7, 8, 9, 10, 11} : Finset ℕ), Loc (progField m)

theorem baseLocOpen_of_lam (h : BaseLocOpenLam) : BaseLocOpen := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | hm
  · exact loc_four
  · exact h m (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hm)

end Karman.Wake.Base

#print axioms Karman.Wake.Stress.baseLap_eq
#print axioms Karman.Wake.Stress.loc_four_of_tame2
#print axioms Karman.Wake.Stress.Tame2.mul
#print axioms Karman.Wake.Stress.Tame2.pw_fst
#print axioms Karman.Wake.Stress.matchedTame2_of_tame2
#print axioms Karman.Wake.Stress.Tame2.comp
#print axioms Karman.Wake.Stress.pw2_rise
#print axioms Karman.Wake.Base.interior_tame2
#print axioms Karman.Wake.Base.contDiff_erf
#print axioms Karman.Wake.Base.contDiff_harmonic
#print axioms Karman.Wake.Base.loc_four_of_exterior
#print axioms Karman.Wake.Base.contDiff_rise
#print axioms Karman.Wake.Base.contDiff_exterior
#print axioms Karman.Wake.Base.matchedTame2
#print axioms Karman.Wake.Base.loc_four
#print axioms Karman.Wake.Base.baseLocOpen_of_lam
