import Karman.BaseLocLam

/-! # The second-order holomorphic `Tame` class `TameH2` (Round 12, toward `LapHoloExt`)

`notes/lean/base-complex-done.md`, Round 12. `TameH2 U R F`: off finitely many z-free lines of the strip, for every
z ∈ U the map q ↦ F z q is C² at q; z ↦ F z q, z ↦ D_q F z (q) v and z ↦ D²_q F z (q) v w are holomorphic on U;
and for ξ ≤ R the value, first and second derivative are bounded by C uniformly in z ∈ U.

Proved here: the class, `congr`, `zero`, `add`, `coeff` (z-only holomorphic bounded coefficients), `ofTame2`
(z-free lifts of a real `Tame2`) and `mul`; the bridge `lapHoloExt_of_tameH2`; the cutoff `tameH2_extC`; and
`baseLocOpen_of_exteriorC`; `comp_entire`, `comp_sector`, `tameH2_sqrt_leaf` and the four leaves (Gaussian,
w e^{−w²}, erfC(√z y), erfC(√2 √z y)). First open lemma: `tameH2_elementary`, then harmonic, packet, exteriorC.
-/

noncomputable section
namespace Karman.Wake.Stress
open MeasureTheory Set Filter Real Karman.Wake.BaseBound Metric
open scoped Topology

/-- Second-order holomorphic `Tame` on a parameter set U, bounded on ξ ≤ R. -/
def TameH2 (U : Set ℂ) (R : ℝ) (F : ℂ → ℝ × ℝ → ℂ) : Prop :=
  ∃ K1 K2 : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ strip, q.1 ∉ K1 → q.2 ∉ K2 →
    (∀ z ∈ U, ContDiffAt ℝ 2 (F z) q) ∧
    DifferentiableOn ℂ (fun z => F z q) U ∧
    (∀ v, DifferentiableOn ℂ (fun z => fderiv ℝ (F z) q v) U) ∧
    (∀ v w, DifferentiableOn ℂ (fun z => fderiv ℝ (fderiv ℝ (F z)) q v w) U) ∧
    (q.1 ≤ R → ∀ z ∈ U, ‖F z q‖ ≤ C ∧ ‖fderiv ℝ (F z) q‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (F z)) q‖ ≤ C)

namespace TameH2
variable {U : Set ℂ} {R : ℝ}

lemma congr {F G : ℂ → ℝ × ℝ → ℂ} (h : ∀ z q, F z q = G z q) (hF : TameH2 U R F) : TameH2 U R G := by
  have e : F = G := funext fun z => funext fun q => h z q
  exact e ▸ hF

lemma zero : TameH2 U R (fun _ _ => 0) := by
  refine ⟨∅, ∅, 0, le_rfl, fun q _ _ _ => ⟨fun z _ => contDiffAt_const, differentiableOn_const _,
    fun v => ?_, fun v w => ?_, fun _ z _ => ⟨by simp, by simp, ?_⟩⟩⟩
  · simp only [fderiv_const_apply]; exact differentiableOn_const _
  · have : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by funext y; simp
    simp only [this, fderiv_const_apply, zero_apply]
    exact differentiableOn_const _
  · have : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by funext y; simp
    rw [this]; simp only [fderiv_const_apply]; exact ContinuousLinearMap.opNorm_zero.le

/-- fderiv of a sum near a point where both summands are C²: the second derivative is additive. -/
lemma fderiv2_add {f g : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) (hg : ContDiffAt ℝ 2 g q) :
    fderiv ℝ (fderiv ℝ (fun y => f y + g y)) q = fderiv ℝ (fderiv ℝ f) q + fderiv ℝ (fderiv ℝ g) q := by
  have hev : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 q] fun y => fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y a b
    exact fderiv_add (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))
  rw [hev.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

lemma add {F G : ℂ → ℝ × ℝ → ℂ} (hF : TameH2 U R F) (hG : TameH2 U R G) :
    TameH2 U R (fun z q => F z q + G z q) := by
  obtain ⟨K1, L1, C1, hC1, h1⟩ := hF
  obtain ⟨K2, L2, C2, hC2, h2⟩ := hG
  refine ⟨K1 ∪ K2, L1 ∪ L2, C1 + C2, add_nonneg hC1 hC2, fun q hq hk hl => ?_⟩
  simp only [Finset.mem_union, not_or] at hk hl
  obtain ⟨c1, f1, g1, s1, b1⟩ := h1 q hq hk.1 hl.1
  obtain ⟨c2, f2, g2, s2, b2⟩ := h2 q hq hk.2 hl.2
  have hd1 : ∀ z ∈ U, fderiv ℝ (fun q => F z q + G z q) q = fderiv ℝ (F z) q + fderiv ℝ (G z) q :=
    fun z hz => fderiv_add ((c1 z hz).differentiableAt (by norm_num))
      ((c2 z hz).differentiableAt (by norm_num))
  have hd2 : ∀ z ∈ U, fderiv ℝ (fderiv ℝ (fun q => F z q + G z q)) q =
      fderiv ℝ (fderiv ℝ (F z)) q + fderiv ℝ (fderiv ℝ (G z)) q :=
    fun z hz => fderiv2_add (c1 z hz) (c2 z hz)
  refine ⟨fun z hz => (c1 z hz).add (c2 z hz), f1.add f2,
    fun v => ((g1 v).add (g2 v)).congr fun z hz => by rw [hd1 z hz]; rfl,
    fun v w => ((s1 v w).add (s2 v w)).congr fun z hz => by rw [hd2 z hz]; rfl, fun hR z hz => ?_⟩
  obtain ⟨v1, d1, e1⟩ := b1 hR z hz
  obtain ⟨v2, d2, e2⟩ := b2 hR z hz
  refine ⟨(norm_add_le _ _).trans (add_le_add v1 v2), ?_, ?_⟩
  · rw [hd1 z hz]; exact (norm_add_le _ _).trans (add_le_add d1 d2)
  · rw [hd2 z hz]; exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add e1 e2)

/-- A z-only coefficient, holomorphic and bounded by M on U. -/
lemma coeff {c : ℂ → ℂ} {M : ℝ} (hc : DifferentiableOn ℂ c U) (hM : ∀ z ∈ U, ‖c z‖ ≤ M) :
    TameH2 U R (fun z _ => c z) := by
  have h1 : ∀ z, fderiv ℝ (fun _ : ℝ × ℝ => c z) = fun _ => 0 := fun z => by funext y; simp
  refine ⟨∅, ∅, max M 0, le_max_right _ _, fun q _ _ _ => ⟨fun z _ => contDiffAt_const, hc,
    fun v => ?_, fun v w => ?_, fun _ z hz => ⟨(hM z hz).trans (le_max_left _ _), ?_, ?_⟩⟩⟩
  · simp only [fderiv_const_apply]; exact differentiableOn_const _
  · simp only [h1, fderiv_const_apply, zero_apply]
    exact differentiableOn_const _
  · simp
  · rw [h1]; simp only [fderiv_const_apply]
    exact ContinuousLinearMap.opNorm_zero.le.trans (le_max_right _ _)

/-- A z-free lift of a real `Tame2` function. -/
lemma ofTame2 {f : ℝ × ℝ → ℝ} (hf : Tame2 R f) : TameH2 U R (fun _ q => ((f q : ℝ) : ℂ)) := by
  obtain ⟨K, T, C, hC, h⟩ := hf
  refine ⟨K, T, C, hC, fun q hq h1 h2 => ⟨fun z _ => ?_, differentiableOn_const _,
    fun v => differentiableOn_const _, fun v w => differentiableOn_const _, fun hR z _ => ?_⟩⟩
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp q (h q hq h1 h2).1
  obtain ⟨hc, hb⟩ := h q hq h1 h2
  have e : ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => ((f q : ℝ) : ℂ)) q‖ =
      ‖iteratedFDeriv ℝ n f q‖ := fun n hn =>
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hc (by exact_mod_cast hn)
  refine ⟨?_, ?_, ?_⟩
  · have := hb hR 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this
    rw [Complex.norm_real]; exact this
  · have := hb hR 1 (by norm_num)
    rw [← e 1 (by norm_num), norm_iteratedFDeriv_one] at this
    exact this
  · have := hb hR 2 le_rfl
    rw [← e 2 le_rfl] at this
    have k : ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => ((f q : ℝ) : ℂ)) q‖ =
        ‖fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => ((f q : ℝ) : ℂ))) q‖ := by
      have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1)
        (f := fun q : ℝ × ℝ => ((f q : ℝ) : ℂ)) (x := q)
      rw [norm_iteratedFDeriv_one] at this
      exact this.symm
    rw [k] at this
    exact this

lemma norm_smulRight_le' (c : ℝ × ℝ →L[ℝ] ℂ) (f : ℝ × ℝ →L[ℝ] ℂ) :
    ‖c.smulRight f‖ ≤ ‖c‖ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul]
  calc ‖c x‖ * ‖f‖ ≤ (‖c‖ * ‖x‖) * ‖f‖ := by gcongr; exact c.le_opNorm x
    _ = ‖c‖ * ‖f‖ * ‖x‖ := by ring

/-- The second derivative of a product at a point where both factors are C². -/
lemma fderiv2_mul {f g : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) (hg : ContDiffAt ℝ 2 g q) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) q =
      (f q • fderiv ℝ (fderiv ℝ g) q + (fderiv ℝ f q).smulRight (fderiv ℝ g q)) +
      (g q • fderiv ℝ (fderiv ℝ f) q + (fderiv ℝ g q).smulRight (fderiv ℝ f q)) := by
  have hev : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 q]
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y a b
    exact fderiv_mul (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))
  have df1 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dg1 := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have df0 := hf.differentiableAt (by norm_num)
  have dg0 := hg.differentiableAt (by norm_num)
  rw [hev.fderiv_eq]
  exact ((df0.hasFDerivAt.smul dg1.hasFDerivAt).add (dg0.hasFDerivAt.smul df1.hasFDerivAt)).fderiv

lemma mul {F G : ℂ → ℝ × ℝ → ℂ} (hF : TameH2 U R F) (hG : TameH2 U R G) :
    TameH2 U R (fun z q => F z q * G z q) := by
  obtain ⟨K1, L1, C1, hC1, h1⟩ := hF
  obtain ⟨K2, L2, C2, hC2, h2⟩ := hG
  refine ⟨K1 ∪ K2, L1 ∪ L2, 4 * (C1 * C2), by positivity, fun q hq hk hl => ?_⟩
  simp only [Finset.mem_union, not_or] at hk hl
  obtain ⟨c1, f1, g1, s1, b1⟩ := h1 q hq hk.1 hl.1
  obtain ⟨c2, f2, g2, s2, b2⟩ := h2 q hq hk.2 hl.2
  have hd1 : ∀ z ∈ U, fderiv ℝ (fun q => F z q * G z q) q =
      F z q • fderiv ℝ (G z) q + G z q • fderiv ℝ (F z) q :=
    fun z hz => fderiv_mul ((c1 z hz).differentiableAt (by norm_num))
      ((c2 z hz).differentiableAt (by norm_num))
  have hd2 : ∀ z ∈ U, fderiv ℝ (fderiv ℝ (fun q => F z q * G z q)) q =
      (F z q • fderiv ℝ (fderiv ℝ (G z)) q + (fderiv ℝ (F z) q).smulRight (fderiv ℝ (G z) q)) +
      (G z q • fderiv ℝ (fderiv ℝ (F z)) q + (fderiv ℝ (G z) q).smulRight (fderiv ℝ (F z) q)) :=
    fun z hz => fderiv2_mul (c1 z hz) (c2 z hz)
  refine ⟨fun z hz => (c1 z hz).mul (c2 z hz), f1.mul f2, fun v => ?_, fun v w => ?_, fun hR z hz => ?_⟩
  · refine ((f1.mul (g2 v)).add (f2.mul (g1 v))).congr fun z hz => ?_
    rw [hd1 z hz]; simp [smul_eq_mul]
  · refine (((f1.mul (s2 v w)).add ((g1 v).mul (g2 w))).add
      ((f2.mul (s1 v w)).add ((g2 v).mul (g1 w)))).congr fun z hz => ?_
    rw [hd2 z hz]; simp [smul_eq_mul]
  obtain ⟨v1, d1, e1⟩ := b1 hR z hz
  obtain ⟨v2, d2, e2⟩ := b2 hR z hz
  have n1 := norm_nonneg (F z q)
  have n2 := norm_nonneg (G z q)
  have n3 := norm_nonneg (fderiv ℝ (F z) q)
  have n4 := norm_nonneg (fderiv ℝ (G z) q)
  have p : C1 * C2 ≤ 4 * (C1 * C2) := by nlinarith [mul_nonneg hC1 hC2]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]; exact (mul_le_mul v1 v2 n2 hC1).trans p
  · rw [hd1 z hz]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    nlinarith [mul_le_mul v1 d2 n4 hC1, mul_le_mul v2 d1 n3 hC2, mul_nonneg hC1 hC2]
  · rw [hd2 z hz]
    refine (ContinuousLinearMap.opNorm_add_le _ _).trans ?_
    refine (add_le_add (ContinuousLinearMap.opNorm_add_le _ _)
      (ContinuousLinearMap.opNorm_add_le _ _)).trans ?_
    rw [norm_smul, norm_smul]
    have q1 := norm_smulRight_le' (fderiv ℝ (F z) q) (fderiv ℝ (G z) q)
    have q2 := norm_smulRight_le' (fderiv ℝ (G z) q) (fderiv ℝ (F z) q)
    have n5 := norm_nonneg (fderiv ℝ (fderiv ℝ (F z)) q)
    have n6 := norm_nonneg (fderiv ℝ (fderiv ℝ (G z)) q)
    nlinarith [mul_le_mul v1 e2 n6 hC1, mul_le_mul v2 e1 n5 hC2, mul_le_mul d1 d2 n4 hC1,
      mul_le_mul d2 d1 n3 hC2, mul_nonneg hC1 hC2]

/-- Second derivative of H ∘ φ, H entire, φ C² at q. -/
lemma fderiv2_compH {H : ℂ → ℂ} (hH : Differentiable ℂ H) {φ : ℝ × ℝ → ℂ} {q : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ q) :
    fderiv ℝ (fderiv ℝ (fun y => H (φ y))) q =
      deriv H (φ q) • fderiv ℝ (fderiv ℝ φ) q +
        (deriv (deriv H) (φ q) • fderiv ℝ φ q).smulRight (fderiv ℝ φ q) := by
  have hH' : Differentiable ℂ (deriv H) := by
    have := hH.differentiableOn.deriv isOpen_univ
    exact differentiableOn_univ.1 this
  have hev : fderiv ℝ (fun y => H (φ y)) =ᶠ[𝓝 q] fun y => deriv H (φ y) • fderiv ℝ φ y := by
    filter_upwards [hφ.eventually (by simp)] with y a
    exact ((hH (φ y)).hasDerivAt.comp_hasFDerivAt y (a.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have df1 := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have df0 := hφ.differentiableAt (by norm_num)
  have hc : HasFDerivAt (fun y => deriv H (φ y)) (deriv (deriv H) (φ q) • fderiv ℝ φ q) q :=
    (hH' (φ q)).hasDerivAt.comp_hasFDerivAt q df0.hasFDerivAt
  rw [hev.fderiv_eq]
  exact (hc.smul df1.hasFDerivAt).fderiv

/-- Composition with an entire H whose value and first two derivatives are bounded on a set S that contains
the values of Φ. -/
lemma comp_entire {H : ℂ → ℂ} {Φ : ℂ → ℝ × ℝ → ℂ} {S : Set ℂ} {M0 M1 M2 : ℝ}
    (hH : Differentiable ℂ H) (hΦ : TameH2 U R Φ) (hS : ∀ z ∈ U, ∀ q, Φ z q ∈ S)
    (h0 : 0 ≤ M0) (h1 : 0 ≤ M1) (h2 : 0 ≤ M2)
    (hb : ∀ w ∈ S, ‖H w‖ ≤ M0 ∧ ‖deriv H w‖ ≤ M1 ∧ ‖deriv (deriv H) w‖ ≤ M2) :
    TameH2 U R (fun z q => H (Φ z q)) := by
  obtain ⟨K1, L1, C, hC, h⟩ := hΦ
  have hH' : Differentiable ℂ (deriv H) := by
    have := hH.differentiableOn.deriv isOpen_univ
    exact differentiableOn_univ.1 this
  have hH'' : Differentiable ℂ (deriv (deriv H)) := by
    have := hH'.differentiableOn.deriv isOpen_univ
    exact differentiableOn_univ.1 this
  refine ⟨K1, L1, M0 + M1 * C + M2 * C * C + M1 * C, by positivity, fun q hq hk hl => ?_⟩
  obtain ⟨c1, f1, g1, s1, b1⟩ := h q hq hk hl
  have hd1 : ∀ z ∈ U, fderiv ℝ (fun q => H (Φ z q)) q = deriv H (Φ z q) • fderiv ℝ (Φ z) q :=
    fun z hz => ((hH (Φ z q)).hasDerivAt.comp_hasFDerivAt q
      ((c1 z hz).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hd2 : ∀ z ∈ U, fderiv ℝ (fderiv ℝ (fun q => H (Φ z q))) q =
      deriv H (Φ z q) • fderiv ℝ (fderiv ℝ (Φ z)) q +
        (deriv (deriv H) (Φ z q) • fderiv ℝ (Φ z) q).smulRight (fderiv ℝ (Φ z) q) :=
    fun z hz => fderiv2_compH hH (c1 z hz)
  have hCD : ContDiff ℝ 2 H := (hH.contDiff (n := 2)).restrict_scalars ℝ
  refine ⟨fun z hz => hCD.contDiffAt.comp q (c1 z hz), hH.comp_differentiableOn f1,
    fun v => ?_, fun v w => ?_, fun hR z hz => ?_⟩
  · refine ((hH'.comp_differentiableOn f1).mul (g1 v)).congr fun z hz => ?_
    rw [hd1 z hz]; simp [smul_eq_mul]
  · refine (((hH'.comp_differentiableOn f1).mul (s1 v w)).add
      (((hH''.comp_differentiableOn f1).mul (g1 v)).mul (g1 w))).congr fun z hz => ?_
    rw [hd2 z hz]; simp [smul_eq_mul]
  obtain ⟨v1, d1, e1⟩ := b1 hR z hz
  obtain ⟨a0, a1, a2⟩ := hb _ (hS z hz q)
  have n3 := norm_nonneg (fderiv ℝ (Φ z) q)
  have n5 := norm_nonneg (fderiv ℝ (fderiv ℝ (Φ z)) q)
  have m1 := norm_nonneg (deriv H (Φ z q))
  have m2 := norm_nonneg (deriv (deriv H) (Φ z q))
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg h1 hC, mul_nonneg (mul_nonneg h2 hC) hC]
  · rw [hd1 z hz, norm_smul]
    nlinarith [mul_le_mul a1 d1 n3 h1, mul_nonneg h1 hC, mul_nonneg (mul_nonneg h2 hC) hC]
  · rw [hd2 z hz]
    refine (ContinuousLinearMap.opNorm_add_le _ _).trans ?_
    rw [norm_smul]
    have q1 := norm_smulRight_le' (deriv (deriv H) (Φ z q) • fderiv ℝ (Φ z) q) (fderiv ℝ (Φ z) q)
    rw [norm_smul] at q1
    nlinarith [mul_le_mul a1 e1 n5 h1, mul_le_mul a2 d1 n3 h2,
      mul_le_mul (mul_le_mul a2 d1 n3 h2) d1 n3 (mul_nonneg h2 hC), mul_nonneg h1 hC]

/-- **Sector composition, second order.** The analogue of `TameH.comp_sector` with H″ also bounded on the
sector a₀‖w‖² ≤ Re w² and a real `Tame2 R g` in place of `Tame b g`. -/
lemma comp_sector {H s : ℂ → ℂ} {g : ℝ × ℝ → ℝ} {a₀ M0 M1 M2 S₀ : ℝ}
    (hH : Differentiable ℂ H)
    (hHb : ∀ w : ℂ, a₀ * ‖w‖ ^ 2 ≤ (w ^ 2).re →
      ‖H w‖ ≤ M0 ∧ ‖deriv H w‖ ≤ M1 ∧ ‖deriv (deriv H) w‖ ≤ M2)
    (h0 : 0 ≤ M0) (h1 : 0 ≤ M1) (h2 : 0 ≤ M2)
    (hs : DifferentiableOn ℂ s U) (hS : ∀ z ∈ U, ‖s z‖ ≤ S₀)
    (hsec : ∀ z ∈ U, ∀ r : ℝ, a₀ * ‖s z * r‖ ^ 2 ≤ ((s z * r) ^ 2).re) (hg : Tame2 R g) :
    TameH2 U R (fun z q => H (s z * (g q : ℂ))) :=
  comp_entire (S := {w : ℂ | a₀ * ‖w‖ ^ 2 ≤ (w ^ 2).re}) hH
    (((coeff (R := R) hs hS).mul (ofTame2 hg)).congr fun _ _ => rfl)
    (fun z hz q => hsec z hz (g q)) h0 h1 h2 hHb

end TameH2

/-- Line derivative of DF along ξ, for complex-valued F that is C² at q. -/
lemma hasDerivAt_line1C {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (h2 : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun s => fderiv ℝ f (s, q.2) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ f) q ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ))) q.1 := by
  have hline : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hF : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) q :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD := hF.comp_hasDerivAt q.1 hline
  have := hD.clm_apply (hasDerivAt_const q.1 ((1 : ℝ), (0 : ℝ)))
  simpa using this

/-- Line derivative of DF along θ, for complex-valued F that is C² at q. -/
lemma hasDerivAt_line2C {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (h2 : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun t => fderiv ℝ f (q.1, t) ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ f) q ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ))) q.2 := by
  have hline : HasDerivAt (fun t : ℝ => (q.1, t)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hF : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) q :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD := hF.comp_hasDerivAt q.2 hline
  have := hD.clm_apply (hasDerivAt_const q.2 ((0 : ℝ), (1 : ℝ)))
  simpa using this

lemma norm_fderiv2_apply_le (A : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ) (v : ℝ × ℝ) (hv : ‖v‖ = 1) :
    ‖A v v‖ ≤ ‖A‖ := by
  calc ‖A v v‖ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
    _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := by gcongr; exact A.le_opNorm v
    _ = ‖A‖ := by rw [hv, mul_one, mul_one]

/-- The bridge: a `TameH2` exterior piece on a disc round LC, bounded for ξ ≤ ξL, gives `LapHoloExt`. -/
theorem lapHoloExt_of_tameH2 {R : ℝ} (hR : 0 < R)
    (h : TameH2 (ball (LC : ℂ) R) TrialStream.ξL extC) : LapHoloExt := by
  obtain ⟨K1, K2, C, hC, h⟩ := h
  refine ⟨R, hR, K1, K2, 2 * C, fun q hq h1 h2 => ?_⟩
  obtain ⟨c, _, _, s, b⟩ := h q hq h1 h2
  have e : ∀ z ∈ ball (LC : ℂ) R, lapL (extC z) q =
      fderiv ℝ (fderiv ℝ (extC z)) q ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) +
      fderiv ℝ (fderiv ℝ (extC z)) q ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) := fun z hz => by
    unfold lapL
    rw [(hasDerivAt_line1C (c z hz)).deriv, (hasDerivAt_line2C (c z hz)).deriv]
  refine ⟨fun z hz => ⟨(hasDerivAt_line1C (c z hz)).differentiableAt,
    (hasDerivAt_line2C (c z hz)).differentiableAt⟩,
    ((s _ _).add (s _ _)).congr fun z hz => e z hz, fun hq1 z hz => ?_⟩
  obtain ⟨_, _, b2⟩ := b hq1 z hz
  rw [e z hz]
  have n1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
  have n2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp
  refine (norm_add_le _ _).trans ?_
  have := norm_fderiv2_apply_le (fderiv ℝ (fderiv ℝ (extC z)) q) _ n1
  have := norm_fderiv2_apply_le (fderiv ℝ (fderiv ℝ (extC z)) q) _ n2
  linarith

/-- `BaseLocOpen` from a `TameH2` exterior piece. -/
theorem baseLocOpen_of_tameH2 {R : ℝ} (hR : 0 < R)
    (h : TameH2 (ball (LC : ℂ) R) TrialStream.ξL extC) : BaseLocOpen :=
  baseLocOpen_of_lapHoloExt (lapHoloExt_of_tameH2 hR h)

/-- The cutoff: extC = rise(bx 167, bx 174, ξ) · exteriorC is `TameH2` when exteriorC is. -/
lemma tameH2_extC {U : Set ℂ} {R : ℝ}
    (h : TameH2 U R (fun z q => Karman.BaseC.exteriorC z q.1 q.2)) : TameH2 U R extC :=
  ((TameH2.ofTame2 (Karman.Wake.Base.blend_tame2 R)).mul h).congr fun _ _ => rfl

/-- `BaseLocOpen` from the exterior stream as `TameH2` on a disc round LC, bounded for ξ ≤ ξL. -/
theorem baseLocOpen_of_exteriorC {R : ℝ} (hR : 0 < R)
    (h : TameH2 (ball (LC : ℂ) R) TrialStream.ξL (fun z q => Karman.BaseC.exteriorC z q.1 q.2)) :
    BaseLocOpen :=
  baseLocOpen_of_tameH2 hR (tameH2_extC h)

open Karman.BaseC in
/-- The sqrt-sector leaf, second order: an entire H bounded with H′ and H″ on the sector a₀‖w‖² ≤ Re w²,
a₀ = (l − R)/(l + R), gives (z, q) ↦ H(√z · θ/(2t)), t = e^{−ξ/2}, as `TameH2` on the disc, for every bound ξ ≤ b. -/
theorem tameH2_sqrt_leaf {l R b : ℝ} (hR : 0 < R) (hRl : R < l) {H : ℂ → ℂ} {M0 M1 M2 : ℝ}
    (hH : Differentiable ℂ H) (h0 : 0 ≤ M0) (h1 : 0 ≤ M1) (h2 : 0 ≤ M2)
    (hHb : ∀ w : ℂ, (l - R) / (l + R) * ‖w‖ ^ 2 ≤ (w ^ 2).re →
      ‖H w‖ ≤ M0 ∧ ‖deriv H w‖ ≤ M1 ∧ ‖deriv (deriv H) w‖ ≤ M2) :
    TameH2 (ball (l : ℂ) R) b
      (fun z q => H (sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ))) := by
  have hl : 0 < l := hR.trans hRl
  have hre : ∀ z ∈ ball (l : ℂ) R, l - R < z.re ∧ ‖z‖ < l + R := fun z hz => by
    have h : ‖z - (l : ℂ)‖ < R := by rw [← dist_eq_norm]; exact hz
    have h1 : |(z - (l : ℂ)).re| ≤ ‖z - (l : ℂ)‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    refine ⟨by linarith [(abs_le.1 (h1.trans h.le)).1, neg_abs_le (z.re - l), abs_lt.1 (lt_of_le_of_lt h1 h)], ?_⟩
    calc ‖z‖ = ‖(z - (l : ℂ)) + (l : ℂ)‖ := by ring_nf
      _ ≤ ‖z - (l : ℂ)‖ + ‖(l : ℂ)‖ := norm_add_le _ _
      _ < R + l := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]; linarith
      _ = l + R := by ring
  have hsec : ∀ z ∈ ball (l : ℂ) R, ∀ r : ℝ,
      (l - R) / (l + R) * ‖sqrtC z * r‖ ^ 2 ≤ ((sqrtC z * r) ^ 2).re := fun z hz r => by
    obtain ⟨h1, h2⟩ := hre z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1; linarith
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [re_sq_sqrtC_mul z hz0 r]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by linarith) hn]
    nlinarith [norm_nonneg z]
  have hsd : DifferentiableOn ℂ sqrtC (ball (l : ℂ) R) :=
    differentiableOn_sqrtC.mono fun z hz => show 0 < z.re by linarith [(hre z hz).1]
  have hS : ∀ z ∈ ball (l : ℂ) R, ‖sqrtC z‖ ≤ l + R + 1 := fun z hz => by
    have hn : ‖sqrtC z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, sqrtC_sq]
    nlinarith [(hre z hz).2, norm_nonneg (sqrtC z)]
  have hg : Tame2 b (fun q : ℝ × ℝ => q.2 / (2 * exp (-q.1 / 2))) := by
    apply Tame2.of_contDiff
    have : ∀ q : ℝ × ℝ, 2 * exp (-q.1 / 2) ≠ 0 := fun q => by positivity
    exact ContDiff.div (by fun_prop) (by fun_prop) this
  exact TameH2.comp_sector hH hHb h0 h1 h2 hsd hS hsec hg

open Karman.BaseC in
lemma hasDerivAt_gauss' (w : ℂ) :
    HasDerivAt (fun w : ℂ => -(2 * w) * Complex.exp (-w ^ 2))
      ((4 * w ^ 2 - 2) * Complex.exp (-w ^ 2)) w := by
  have h := ((hasDerivAt_id' w).const_mul (-2 : ℂ)).mul (hasDerivAt_gauss w)
  have e : (fun w : ℂ => -(2 * w) * Complex.exp (-w ^ 2)) =
      (fun y : ℂ => -2 * y) * fun w : ℂ => Complex.exp (-w ^ 2) := by
    funext y; simp only [Pi.mul_apply]; ring
  rw [e]; exact h.congr_deriv (by ring)

open Karman.BaseC in
/-- The Gaussian leaf, second order: (z, q) ↦ exp(−(√z θ/(2t))²) is `TameH2` on the disc, every bound b. -/
theorem tameH2_gauss_leaf {l R b : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH2 (ball (l : ℂ) R) b
      (fun z q => Complex.exp (-(sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ)) ^ 2)) := by
  have ha : 0 < (l - R) / (l + R) := div_pos (by linarith) (by linarith)
  set B := 1 + 2 / ((l - R) / (l + R)) ^ 2
  have hB : 0 ≤ B := by positivity
  have hd : deriv (fun w : ℂ => Complex.exp (-w ^ 2)) = fun w => -(2 * w) * Complex.exp (-w ^ 2) :=
    funext fun w => (hasDerivAt_gauss w).deriv
  refine tameH2_sqrt_leaf hR hRl (M0 := B) (M1 := 2 * B) (M2 := 6 * B)
    (fun w => (hasDerivAt_gauss w).differentiableAt) hB (by positivity) (by positivity) fun w hw => ?_
  have hb := gauss_sector_le ha w hw
  have hx : ‖w‖ ≤ 1 + ‖w‖ ^ 4 := by
    nlinarith [sq_nonneg (‖w‖ ^ 2 - 1 / 2), sq_nonneg (‖w‖ - 1 / 2)]
  have hx2 : 2 + 4 * ‖w‖ ^ 2 ≤ 6 * (1 + ‖w‖ ^ 4) := by nlinarith [sq_nonneg (‖w‖ ^ 2 - 1)]
  have hn := norm_nonneg (Complex.exp (-w ^ 2))
  refine ⟨by nlinarith [pow_nonneg (norm_nonneg w) 4], ?_, ?_⟩
  · rw [hd, norm_mul, norm_neg, norm_mul, Complex.norm_two]
    nlinarith [norm_nonneg w]
  · rw [hd, (hasDerivAt_gauss' w).deriv, norm_mul]
    have h1 : ‖(4 : ℂ) * w ^ 2 - 2‖ ≤ 2 + 4 * ‖w‖ ^ 2 := by
      calc ‖(4 : ℂ) * w ^ 2 - 2‖ ≤ ‖(4 : ℂ) * w ^ 2‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ = 2 + 4 * ‖w‖ ^ 2 := by
          rw [norm_mul, norm_pow, Complex.norm_two]
          norm_num; ring
    nlinarith [mul_le_mul_of_nonneg_right h1 hn, pow_nonneg (norm_nonneg w) 4]

open Karman.BaseC in
lemma hasDerivAt_xgauss' (w : ℂ) :
    HasDerivAt (fun w : ℂ => (1 - 2 * w ^ 2) * Complex.exp (-w ^ 2))
      ((4 * w ^ 3 - 6 * w) * Complex.exp (-w ^ 2)) w := by
  have h1 : HasDerivAt (fun y : ℂ => 1 - 2 * y ^ 2) (-(2 * (2 * w))) w := by
    have := ((hasDerivAt_id' w).mul (hasDerivAt_id' w)).const_mul (2 : ℂ)
    have h2 := (hasDerivAt_const w (1 : ℂ)).sub this
    have e : (fun y : ℂ => 1 - 2 * y ^ 2) =
        (fun _ : ℂ => (1 : ℂ)) - fun y => 2 * ((fun x : ℂ => x) * fun x : ℂ => x) y := by
      funext y; simp only [Pi.mul_apply, Pi.sub_apply]; ring
    rw [e]; exact h2.congr_deriv (by ring)
  have h := h1.mul (hasDerivAt_gauss w)
  have e : (fun w : ℂ => (1 - 2 * w ^ 2) * Complex.exp (-w ^ 2)) =
      (fun y : ℂ => 1 - 2 * y ^ 2) * fun w : ℂ => Complex.exp (-w ^ 2) := by
    funext y; simp only [Pi.mul_apply]
  rw [e]; exact h.congr_deriv (by ring)

open Karman.BaseC in
/-- The leaf y e^{−y²}, y = √z θ/(2t), second order: `TameH2` on the disc, every bound b. -/
theorem tameH2_xgauss_leaf {l R b : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH2 (ball (l : ℂ) R) b
      (fun z q => sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ) *
        Complex.exp (-(sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ)) ^ 2)) := by
  have ha : 0 < (l - R) / (l + R) := div_pos (by linarith) (by linarith)
  set B := 1 + 2 / ((l - R) / (l + R)) ^ 2
  have hB : 0 ≤ B := by positivity
  have hd : deriv (fun w : ℂ => w * Complex.exp (-w ^ 2)) =
      fun w => (1 - 2 * w ^ 2) * Complex.exp (-w ^ 2) :=
    funext fun w => (hasDerivAt_xgauss w).deriv
  refine tameH2_sqrt_leaf hR hRl (H := fun w => w * Complex.exp (-w ^ 2)) (M0 := B) (M1 := 3 * B)
    (M2 := 10 * B) (fun w => (hasDerivAt_xgauss w).differentiableAt) hB (by positivity) (by positivity)
    fun w hw => ?_
  have hb := gauss_sector_le ha w hw
  have hx : ‖w‖ ≤ 1 + ‖w‖ ^ 4 := by
    nlinarith [sq_nonneg (‖w‖ ^ 2 - 1 / 2), sq_nonneg (‖w‖ - 1 / 2)]
  have hx2 : 1 + 2 * ‖w‖ ^ 2 ≤ 3 * (1 + ‖w‖ ^ 4) := by nlinarith [sq_nonneg (‖w‖ ^ 2 - 1)]
  have hx3 : 4 * ‖w‖ ^ 3 + 6 * ‖w‖ ≤ 10 * (1 + ‖w‖ ^ 4) := by
    nlinarith [sq_nonneg (‖w‖ ^ 2 - 1), sq_nonneg (‖w‖ - 1), norm_nonneg w,
      mul_nonneg (norm_nonneg w) (sq_nonneg (‖w‖ - 1))]
  have hn := norm_nonneg (Complex.exp (-w ^ 2))
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]; nlinarith [pow_nonneg (norm_nonneg w) 4]
  · rw [hd, norm_mul]
    have h1 : ‖(1 : ℂ) - 2 * w ^ 2‖ ≤ 1 + 2 * ‖w‖ ^ 2 := by
      calc ‖(1 : ℂ) - 2 * w ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖2 * w ^ 2‖ := norm_sub_le _ _
        _ = 1 + 2 * ‖w‖ ^ 2 := by rw [norm_mul, norm_pow, Complex.norm_two, norm_one]
    nlinarith [mul_le_mul_of_nonneg_right h1 hn, pow_nonneg (norm_nonneg w) 4]
  · rw [hd, (hasDerivAt_xgauss' w).deriv, norm_mul]
    have h1 : ‖(4 : ℂ) * w ^ 3 - 6 * w‖ ≤ 4 * ‖w‖ ^ 3 + 6 * ‖w‖ := by
      calc ‖(4 : ℂ) * w ^ 3 - 6 * w‖ ≤ ‖(4 : ℂ) * w ^ 3‖ + ‖(6 : ℂ) * w‖ := norm_sub_le _ _
        _ = 4 * ‖w‖ ^ 3 + 6 * ‖w‖ := by
          rw [norm_mul, norm_mul, norm_pow]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right h1 hn, pow_nonneg (norm_nonneg w) 4]

open Karman.BaseC in
/-- The erfC leaf, second order: (z, q) ↦ erfC(√z · θ/(2t)) is `TameH2` on the disc, every bound b. -/
theorem tameH2_erfC_leaf {l R b : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH2 (ball (l : ℂ) R) b
      (fun z q => erfC (sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ))) := by
  set a₀ : ℝ := (l - R) / (l + R)
  have ha₀ : 0 < a₀ := div_pos (by linarith) (by linarith)
  set B := 1 + 2 / a₀ ^ 2
  have hB : 0 ≤ B := by positivity
  have hd : deriv erfC = fun w => ((2 / √π : ℝ) : ℂ) * Complex.exp (-(w ^ 2)) :=
    funext fun w => deriv_erfC w
  have hd2 : ∀ w : ℂ, HasDerivAt (fun w : ℂ => ((2 / √π : ℝ) : ℂ) * Complex.exp (-(w ^ 2)))
      (((2 / √π : ℝ) : ℂ) * (-(2 * w) * Complex.exp (-w ^ 2))) w := fun w =>
    (hasDerivAt_gauss w).const_mul _
  refine tameH2_sqrt_leaf hR hRl (M0 := 1 / √a₀) (M1 := 2 / √π) (M2 := 2 / √π * (2 * B))
    differentiable_erfC (by positivity) (by positivity) (by positivity) fun w hw => ?_
  refine ⟨norm_erfC_le_of_re w ha₀ hw, norm_deriv_erfC_le (le_trans (by positivity) hw), ?_⟩
  have hb := gauss_sector_le ha₀ w hw
  have hx : ‖w‖ ≤ 1 + ‖w‖ ^ 4 := by
    nlinarith [sq_nonneg (‖w‖ ^ 2 - 1 / 2), sq_nonneg (‖w‖ - 1 / 2)]
  have hn := norm_nonneg (Complex.exp (-w ^ 2))
  have hwe : ‖w‖ * ‖Complex.exp (-w ^ 2)‖ ≤ B := by nlinarith [mul_le_mul_of_nonneg_right hx hn]
  rw [hd, (hd2 w).deriv, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / √π)]
  have hc : (0 : ℝ) ≤ 2 / √π := by positivity
  have : 2 * ‖w‖ * ‖Complex.exp (-w ^ 2)‖ ≤ 2 * B := by nlinarith
  exact mul_le_mul_of_nonneg_left this hc

open Karman.BaseC in
/-- The leaf erfC(√2 y), y = √z θ/(2t), second order: `TameH2` on the disc, every bound b. -/
theorem tameH2_erfC_sqrt2_leaf {l R b : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH2 (ball (l : ℂ) R) b
      (fun z q => erfC (((√2 : ℝ) : ℂ) * (sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ)))) := by
  set a₀ : ℝ := (l - R) / (l + R)
  have ha₀ : 0 < a₀ := div_pos (by linarith) (by linarith)
  have h2 : ‖((√2 : ℝ) : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have h2' : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs2 : ‖((√2 : ℝ) : ℂ)‖ = √2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  set B := 1 + 2 / a₀ ^ 2
  have hB : 0 ≤ B := by positivity
  set c : ℂ := ((√2 : ℝ) : ℂ)
  have hd : deriv (fun w => erfC (c * w)) =
      fun w => ((2 / √π : ℝ) : ℂ) * Complex.exp (-((c * w) ^ 2)) * c :=
    funext fun w => (hasDerivAt_erfC_sqrt2 w).deriv
  have hlin : ∀ w : ℂ, HasDerivAt (fun w : ℂ => c * w) c w := fun w => by
    simpa using (hasDerivAt_id w).const_mul c
  have hd2 : ∀ w : ℂ, HasDerivAt (fun w => ((2 / √π : ℝ) : ℂ) * Complex.exp (-((c * w) ^ 2)) * c)
      (((2 / √π : ℝ) : ℂ) * (-(2 * (c * w)) * Complex.exp (-(c * w) ^ 2) * c) * c) w := fun w =>
    (((hasDerivAt_gauss (c * w)).comp w (hlin w)).const_mul _).mul_const c |>.congr_deriv (by ring)
  refine tameH2_sqrt_leaf hR hRl (H := fun w => erfC (c * w)) (M0 := 1 / √a₀) (M1 := 2 / √π * √2)
    (M2 := 2 / √π * (2 * B) * 2) (fun w => (hasDerivAt_erfC_sqrt2 w).differentiableAt)
    (by positivity) (by positivity) (by positivity) fun w hw => ?_
  have hsec : a₀ * ‖c * w‖ ^ 2 ≤ ((c * w) ^ 2).re := by
    have e : ((2 : ℂ) * w ^ 2).re = 2 * (w ^ 2).re := by simp
    rw [norm_mul, mul_pow, h2, mul_pow, h2', e]
    linarith
  refine ⟨norm_erfC_le_of_re _ ha₀ hsec, ?_, ?_⟩
  · rw [hd]; dsimp only; rw [← deriv_erfC, norm_mul, hs2]
    exact mul_le_mul_of_nonneg_right (norm_deriv_erfC_le (le_trans (by positivity) hsec))
      (Real.sqrt_nonneg 2)
  · have hb := gauss_sector_le ha₀ (c * w) hsec
    have hx : ‖c * w‖ ≤ 1 + ‖c * w‖ ^ 4 := by
      nlinarith [sq_nonneg (‖c * w‖ ^ 2 - 1 / 2), sq_nonneg (‖c * w‖ - 1 / 2)]
    have hn := norm_nonneg (Complex.exp (-(c * w) ^ 2))
    have hwe : ‖c * w‖ * ‖Complex.exp (-(c * w) ^ 2)‖ ≤ B := by
      nlinarith [mul_le_mul_of_nonneg_right hx hn]
    rw [hd, (hd2 w).deriv, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / √π)]
    have hc : (0 : ℝ) ≤ 2 / √π := by positivity
    have hcc : ‖c‖ * ‖c‖ = 2 := by rw [← h2]; ring
    have : 2 * ‖c * w‖ * ‖Complex.exp (-(c * w) ^ 2)‖ ≤ 2 * B := by nlinarith
    calc 2 / √π * (2 * ‖c * w‖ * ‖Complex.exp (-(c * w) ^ 2)‖ * ‖c‖) * ‖c‖
        = 2 / √π * (2 * ‖c * w‖ * ‖Complex.exp (-(c * w) ^ 2)‖) * (‖c‖ * ‖c‖) := by ring
      _ ≤ 2 / √π * (2 * B) * 2 := by
          rw [hcc]; gcongr

end Karman.Wake.Stress

#print axioms Karman.Wake.Stress.TameH2.add
#print axioms Karman.Wake.Stress.TameH2.coeff
#print axioms Karman.Wake.Stress.TameH2.ofTame2
#print axioms Karman.Wake.Stress.TameH2.mul
#print axioms Karman.Wake.Stress.TameH2.comp_entire
#print axioms Karman.Wake.Stress.TameH2.comp_sector
#print axioms Karman.Wake.Stress.lapHoloExt_of_tameH2
#print axioms Karman.Wake.Stress.baseLocOpen_of_tameH2
#print axioms Karman.Wake.Stress.baseLocOpen_of_exteriorC
#print axioms Karman.Wake.Stress.tameH2_sqrt_leaf
#print axioms Karman.Wake.Stress.tameH2_gauss_leaf
#print axioms Karman.Wake.Stress.tameH2_xgauss_leaf
#print axioms Karman.Wake.Stress.tameH2_erfC_leaf
#print axioms Karman.Wake.Stress.tameH2_erfC_sqrt2_leaf
