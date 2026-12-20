import Karman.BaseTameH2

/-! # `BaseLocOpen` with no hypothesis (Round 13)

`notes/lean/base-complex-done.md`, Round 13. The second-order mirror of the exterior chain of `BaseHoloExt`:
the complex exterior stream exteriorC = harmonicC + elementaryC + polynomialPacketC is `TameH2` on every disc
|z − l| < r with 0 < r < l, for every bound ξ ≤ B. With l = LC, r = LC/2, B = ξL, `baseLocOpen_of_exteriorC`
gives **`baseLocOpen : BaseLocOpen`**.

`TameH2` asks for bounds only on ξ ≤ B (no growth order), so every z-free real factor that is C² on the plane
(t = e^{−ξ/2}, ξ, the cutoffs 1 − rise, the packet profiles of v = bθ/t, the harmonic angular factors) enters
through `Tame2.of_contDiff` (`TameH2.ofC2`), and every z-only coefficient holomorphic on the closed disc through
compactness (`TameH2.coeff_closedBall`). The √z-dependence is carried by the five leaves of `BaseTameH2`.
-/

noncomputable section
namespace Karman.Wake.Stress
open MeasureTheory Set Filter Real Karman.Wake.BaseBound Metric Karman.BaseC Karman.Wake.Base
open scoped Topology

/-! ## General additions to the `TameH2` calculus -/

namespace TameH2
variable {U : Set ℂ} {R : ℝ}

/-- A z-free lift of a real function that is C² on the plane. -/
lemma ofC2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : TameH2 U R (fun _ q => ((f q : ℝ) : ℂ)) :=
  ofTame2 (Tame2.of_contDiff hf)

lemma const (c : ℂ) : TameH2 U R (fun _ _ => c) :=
  coeff (c := fun _ => c) (M := ‖c‖) (differentiableOn_const c) fun _ _ => le_rfl

lemma const_mul {F : ℂ → ℝ × ℝ → ℂ} (c : ℂ) (hF : TameH2 U R F) :
    TameH2 U R (fun z q => c * F z q) :=
  (const c).mul hF

lemma sub {F G : ℂ → ℝ × ℝ → ℂ} (hF : TameH2 U R F) (hG : TameH2 U R G) :
    TameH2 U R (fun z q => F z q - G z q) :=
  (hF.add (hG.const_mul (-1))).congr fun z q => by ring

lemma one_sub {F : ℂ → ℝ × ℝ → ℂ} (hF : TameH2 U R F) : TameH2 U R (fun z q => 1 - F z q) :=
  (const 1).sub hF

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℝ × ℝ → ℂ} (h : ∀ i ∈ s, TameH2 U R (F i)) :
    TameH2 U R (fun z q => ∑ i ∈ s, F i z q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr fun z q => by simp
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun z q => (Finset.sum_insert ha).symm

/-- An `if P then 0 else F` with P independent of z and q. -/
lemma ite_zero {F : ℂ → ℝ × ℝ → ℂ} (P : Prop) [Decidable P] (h : ¬P → TameH2 U R F) :
    TameH2 U R (fun z q => if P then 0 else F z q) := by
  by_cases hP : P
  · exact zero.congr fun z q => by simp [hP]
  · exact (h hP).congr fun z q => by simp [hP]

/-- A coefficient holomorphic on the closed disc is bounded on it (compactness), hence `TameH2` on the open disc. -/
lemma coeff_closedBall {l r : ℝ} {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c (closedBall (l : ℂ) r)) :
    TameH2 (ball (l : ℂ) r) R (fun z _ => c z) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (l : ℂ) r).exists_bound_of_continuousOn hc.continuousOn
  exact coeff (hc.mono ball_subset_closedBall) fun z hz => hM z (ball_subset_closedBall hz)

end TameH2

/-! ## The elementary profile -/

/-- **The elementary profile is `TameH2`** on |z − l| < r, 0 < r < l, bounded for ξ ≤ B. -/
theorem tameH2_elementary {l r B : ℝ} (hr : 0 < r) (hrl : r < l) :
    TameH2 (ball (l : ℂ) r) B (fun z q => elementaryC z q.1 q.2 (exp (-q.1 / 2))) := by
  have hre : ∀ z ∈ closedBall (l : ℂ) r, 0 < z.re := fun z hz => by
    linarith [re_pos_of_mem_closedBall hz]
  have hS : TameH2 (ball (l : ℂ) r) B (fun z _ => slopeC z) :=
    TameH2.coeff_closedBall differentiable_slopeC.differentiableOn
  have hA : TameH2 (ball (l : ℂ) r) B (fun z _ => amplitudeC z) :=
    TameH2.coeff_closedBall fun z hz => (differentiableAt_amplitudeC (hre z hz)).differentiableWithinAt
  have h0 : TameH2 (ball (l : ℂ) r) B (fun z _ => -fluxC z / (2 * z)) :=
    TameH2.coeff_closedBall fun z hz =>
      (differentiableAt_w0coeff (ne_zero_of_re_pos (hre z hz))).differentiableWithinAt
  have E := tameH2_erfC_leaf (b := B) hr hrl
  have E2 := tameH2_erfC_sqrt2_leaf (b := B) hr hrl
  have G := tameH2_gauss_leaf (b := B) hr hrl
  have X := tameH2_xgauss_leaf (b := B) hr hrl
  have T : TameH2 (ball (l : ℂ) r) B (fun _ q => ((exp (-q.1 / 2) : ℝ) : ℂ)) :=
    TameH2.ofC2 (f := fun q : ℝ × ℝ => exp (-q.1 / 2)) (by fun_prop)
  have Xi : TameH2 (ball (l : ℂ) r) B (fun _ q => ((q.1 : ℝ) : ℂ)) :=
    TameH2.ofC2 (f := fun q : ℝ × ℝ => q.1) (by fun_prop)
  have hrise := contDiff_rise (show π / 4 < π / 2 by linarith [pi_pos])
  have Cut : TameH2 (ball (l : ℂ) r) B (fun _ q => ((1 - rise (π / 4) (π / 2) q.2 : ℝ) : ℂ)) :=
    TameH2.ofC2 (f := fun q : ℝ × ℝ => 1 - rise (π / 4) (π / 2) q.2) (by fun_prop)
  have P0 := h0.mul E.one_sub
  have P1 := hA.mul ((E2.one_sub.const_mul (((√(π / 2) : ℝ) : ℂ))).add
    ((G.mul E).const_mul (((√π : ℝ) : ℂ) / 2)))
  have A1 := T.mul P1
  have A2 := ((T.mul T).mul Xi).mul (hS.mul X)
  refine (Cut.mul ((P0.add A1).add A2)).congr fun z q => ?_
  rw [elementaryC_eq, elementaryCore_expand]

/-! ## The harmonic part -/

section
open private phase from Karman.BaseExterior

/-- **The harmonic part is `TameH2`** on |z − l| < r, r < l, bounded for ξ ≤ B. -/
theorem tameH2_harmonic {l r B : ℝ} (hrl : r < l) :
    TameH2 (ball (l : ℂ) r) B (fun z q => harmonicC z q.1 q.2 (exp (-q.1 / 2))) := by
  have hre : ∀ z ∈ closedBall (l : ℂ) r, 0 < z.re := fun z hz => by
    linarith [re_pos_of_mem_closedBall hz]
  have c0 : TameH2 (ball (l : ℂ) r) B (fun z _ => fluxC z / (2 * z)) :=
    TameH2.coeff_closedBall fun z hz => ((differentiable_fluxC z).div
      ((differentiableAt_const _).mul differentiableAt_id)
      (mul_ne_zero two_ne_zero (ne_zero_of_re_pos (hre z hz)))).differentiableWithinAt
  have c1 : TameH2 (ball (l : ℂ) r) B (fun z _ => -amplitudeC z * ((√(π / 2) : ℝ) : ℂ)) :=
    TameH2.coeff_closedBall fun z hz =>
      ((differentiableAt_amplitudeC (hre z hz)).neg.mul_const _).differentiableWithinAt
  have H0 := c0.mul (TameH2.ofC2 (U := ball (l : ℂ) r) (R := B)
    (f := fun q : ℝ × ℝ => 1 - q.2 / π) (by fun_prop))
  have H1 := (TameH2.ofC2 (U := ball (l : ℂ) r) (R := B)
    (f := fun q : ℝ × ℝ => exp (-q.1 / 2)) (by fun_prop)).mul
      (c1.mul (TameH2.ofC2 (f := fun q : ℝ × ℝ => Real.cos (q.2 / 2)) (by fun_prop)))
  have H2 : TameH2 (ball (l : ℂ) r) B (fun z q => ∑ j ∈ Finset.Ico (2 : ℕ) 7,
      ((exp (-q.1 / 2) : ℝ) : ℂ) ^ j * ∑ m ∈ Finset.range (j / 2 + 1),
        potentialC z j m * (((Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2) * phase j *
          (((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) ^ m).re : ℝ) : ℂ)) := by
    refine TameH2.sum _ fun j _ => ?_
    have ht : TameH2 (ball (l : ℂ) r) B (fun _ q => ((exp (-q.1 / 2) : ℝ) : ℂ) ^ j) :=
      (TameH2.ofC2 (f := fun q : ℝ × ℝ => exp (-q.1 / 2) ^ j) (by fun_prop)).congr fun z q => by
        simp only [Complex.ofReal_pow]
    refine ht.mul (TameH2.sum _ fun m _ => ?_)
    have hre' : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
    have hof : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    have hexp : ContDiff ℝ 2 Complex.exp := Complex.contDiff_exp
    have him : ContDiff ℝ 2 Complex.im := Complex.imCLM.contDiff
    have hc : ContDiff ℝ 2 (fun q : ℝ × ℝ =>
        (Complex.exp (-Complex.I * (j : ℂ) * ((q.2 : ℝ) : ℂ) / 2) * phase j *
          (((q.1 : ℝ) : ℂ) + Complex.I * ((q.2 - π : ℝ) : ℂ)) ^ m).re) := by
      fun_prop
    exact (TameH2.coeff_closedBall (differentiable_potentialC j m).differentiableOn).mul (TameH2.ofC2 hc)
  refine ((H0.add H1).add H2).congr fun z q => ?_
  simp only [harmonicC]
  ring

end

/-! ## The polynomial packet -/

section
open private b from Karman.BaseExterior

lemma contDiff_v2 : ContDiff ℝ 2 (fun q : ℝ × ℝ => b * q.2 / exp (-q.1 / 2)) :=
  ContDiff.div (by fun_prop) (by fun_prop) fun q => (exp_pos _).ne'

lemma contDiff_cheb2 (n : ℕ) :
    ContDiff ℝ 2 (fun x : ℝ => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x) := by
  have : (fun x : ℝ => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x) = fun x =>
      ∑ i ∈ Finset.range ((Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree + 1),
        (Polynomial.Chebyshev.T ℝ (n : ℤ)).coeff i * x ^ i :=
    funext fun x => Polynomial.eval_eq_sum_range x
  rw [this]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

lemma contDiff_gT (n : ℕ) : ContDiff ℝ 2 (gT n) := by
  have h1 := contDiff_rise (show (7 : ℝ) < 9 by norm_num)
  have hP := contDiff_cheb2 n
  unfold gT
  fun_prop

lemma contDiff_gA : ContDiff ℝ 2 gA := by
  have h1 := contDiff_rise (show (7 : ℝ) < 9 by norm_num)
  unfold gA
  fun_prop

lemma contDiff_gB : ContDiff ℝ 2 gB := by
  have h1 := contDiff_rise (show (7 : ℝ) < 9 by norm_num)
  unfold gB
  fun_prop

/-- One (j, k) term of the packet, cutoff included, second order. -/
lemma tameH2_packet_term {l r B : ℝ} (hrl : r < l) (j k : ℕ) :
    TameH2 (ball (l : ℂ) r) B (fun z q =>
      ∑ n ∈ Finset.range 95, pcC z j k n * ((gT n (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ) +
        c0C z j k * ((gA (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ) +
        c2C z j k * ((gB (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)) := by
  have hs : TameH2 (ball (l : ℂ) r) B (fun z q =>
      ∑ n ∈ Finset.range 95, pcC z j k n * ((gT n (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)) :=
    TameH2.sum _ fun n _ =>
      (TameH2.coeff_closedBall (c := fun z => pcC z j k n) (differentiable_pcC j k n).differentiableOn).mul
        (TameH2.ofC2 (f := fun q : ℝ × ℝ => gT n (b * q.2 / exp (-q.1 / 2)))
          ((contDiff_gT n).comp contDiff_v2))
  have h0 : TameH2 (ball (l : ℂ) r) B (fun z q =>
      c0C z j k * ((gA (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)) :=
    (TameH2.coeff_closedBall (c := fun z => c0C z j k) (differentiableOn_c0C hrl j k)).mul
      (TameH2.ofC2 (f := fun q : ℝ × ℝ => gA (b * q.2 / exp (-q.1 / 2))) (contDiff_gA.comp contDiff_v2))
  have h2 : TameH2 (ball (l : ℂ) r) B (fun z q =>
      c2C z j k * ((gB (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)) :=
    (TameH2.coeff_closedBall (c := fun z => c2C z j k) (differentiableOn_c2C hrl j k)).mul
      (TameH2.ofC2 (f := fun q : ℝ × ℝ => gB (b * q.2 / exp (-q.1 / 2))) (contDiff_gB.comp contDiff_v2))
  exact (hs.add h0).add h2

/-- The packet in the expanded form of `polynomialPacketC_eq` and `cut_adjustedC_eq`, second order. -/
lemma tameH2_packet_sum {l r B : ℝ} (hrl : r < l) :
    TameH2 (ball (l : ℂ) r) B (fun z q => ∑ j ∈ Finset.Ico (2 : ℕ) 9,
      ∑ k ∈ Finset.range ((if j ≤ 6 then j / 2 else (j - 2) / 2) + 1),
        ((exp (-q.1 / 2) : ℝ) : ℂ) ^ j * (if j = 2 ∧ k = 1 then 0 else ((q.1 : ℝ) : ℂ) ^ k *
          (∑ n ∈ Finset.range 95, pcC z j k n * ((gT n (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ) +
            c0C z j k * ((gA (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ) +
            c2C z j k * ((gB (b * q.2 / exp (-q.1 / 2)) : ℝ) : ℂ)))) := by
  refine TameH2.sum _ fun j _ => TameH2.sum _ fun k _ => ?_
  have ht : TameH2 (ball (l : ℂ) r) B (fun _ q => ((exp (-q.1 / 2) : ℝ) : ℂ) ^ j) :=
    (TameH2.ofC2 (f := fun q : ℝ × ℝ => exp (-q.1 / 2) ^ j) (by fun_prop)).congr fun z q => by
      simp only [Complex.ofReal_pow]
  have hx : TameH2 (ball (l : ℂ) r) B (fun _ q => ((q.1 : ℝ) : ℂ) ^ k) :=
    (TameH2.ofC2 (f := fun q : ℝ × ℝ => q.1 ^ k) (by fun_prop)).congr fun z q => by
      simp only [Complex.ofReal_pow]
  exact ht.mul (TameH2.ite_zero (j = 2 ∧ k = 1) fun _ => hx.mul (tameH2_packet_term hrl j k))

/-- **The polynomial packet is `TameH2`** on |z − l| < r, r < l, bounded for ξ ≤ B. -/
theorem tameH2_packet {l r B : ℝ} (hrl : r < l) :
    TameH2 (ball (l : ℂ) r) B (fun z q => polynomialPacketC z q.1 q.2 (exp (-q.1 / 2))) := by
  refine (tameH2_packet_sum hrl).congr fun z q => ?_
  rw [polynomialPacketC_eq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [cut_adjustedC_eq]

end

/-! ## The exterior stream and `BaseLocOpen` -/

/-- **The complex exterior stream is `TameH2`** on |z − l| < r, 0 < r < l, bounded for ξ ≤ B. -/
theorem tameH2_exterior {l r B : ℝ} (hr : 0 < r) (hrl : r < l) :
    TameH2 (ball (l : ℂ) r) B (fun z q => exteriorC z q.1 q.2) :=
  (((tameH2_harmonic hrl).add (tameH2_elementary hr hrl)).add (tameH2_packet hrl)).congr fun _ _ => rfl

lemma LC_pos' : (0 : ℝ) < LC := by norm_num [LC]

/-- **`BaseLocOpen` holds**: the base fields f₄, f₇, …, f₁₁ (second derivatives and λ-derivatives) are `Loc`. -/
theorem baseLocOpen : BaseLocOpen :=
  baseLocOpen_of_exteriorC (R := LC / 2) (half_pos LC_pos')
    (tameH2_exterior (half_pos LC_pos') (half_lt_self LC_pos'))

end Karman.Wake.Stress

#print axioms Karman.Wake.Stress.tameH2_elementary
#print axioms Karman.Wake.Stress.tameH2_harmonic
#print axioms Karman.Wake.Stress.tameH2_packet
#print axioms Karman.Wake.Stress.tameH2_exterior
#print axioms Karman.Wake.Stress.baseLocOpen

namespace Karman.Wake.Stress

/-- **The stress representatives are in L²(Ω)**, unconditionally (`stress_memLp` with `baseLocOpen`). -/
theorem stress_memLp_uncond (A : TrialData.TrialArchive) (k : Fin 2) (i : ℕ) :
    MeasureTheory.MemLp (curlFn (stressFlat A k i)) 2 dx ∧ MeasureTheory.MemLp (velFn (stressFlat A k i)) 2 dx :=
  stress_memLp baseLocOpen A k i

/-- **`rT` is the true feature**, unconditionally: `flatFeature`'s else-0 branch never fires. -/
theorem rT_eq_uncond (A : TrialData.TrialArchive) (k i : ℕ) :
    rT A k i = WithLp.toLp 2
      ((stress_memLp_uncond A (if k = 0 then 0 else 1) i).1.toLp _,
        (stress_memLp_uncond A (if k = 0 then 0 else 1) i).2.toLp _) :=
  rT_eq baseLocOpen A k i

end Karman.Wake.Stress

#print axioms Karman.Wake.Stress.rT_eq_uncond
