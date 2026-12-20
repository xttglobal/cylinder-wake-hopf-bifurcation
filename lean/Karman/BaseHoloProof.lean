import Karman.BaseVariation
import Karman.BaseBoundStrip
import Karman.ErfSector

/-! # Toward `BaseHolo`: the interior part of the complex base stream

`notes/lean/base-complex-done.md`, Round 5. The interior spline stream at complex λ = z is a polynomial in
z − center whose coefficients are six real spline streams `interiorK k` that do not depend on z:

  `interiorC z ξ θ = Σ_{k<6} (z − center)^k · interiorK k ξ θ − wall(ξ, θ)`   (`interiorC_eq`).

Hence (`interior_holo`): off one finite set of lines ξ = c, θ = c of the half strip, independent of z (the union of
the seam sets of the six real streams `interiorK k` and of the wall term), the (ξ, θ)-derivative of the interior
stream is, in every direction v, a polynomial in z (entire), bounded on |z − l| < R by
(Σ_k ρ^k C_k + C_w e^ξ)‖v‖ with ρ = R + |l − center|.

The seam set is produced by `Tame` (an existential over finite sets), applied to z-free functions; it is not a
listed set of knots.
-/

noncomputable section
namespace Karman.BaseC
open Real Karman.Wake.Base Karman.Wake.BaseBound Metric

open private dyadic splineWords rowField from Karman.BaseData
open private basis radialKnot angularBasis from Karman.BaseFlow

/-- The order-k coefficient of the interior spline stream in z − center (a real spline stream). -/
def interiorK (k : ℕ) (ξ θ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico (2 : ℕ) 186, basis radialKnot ξ 12 i *
    ∑ j ∈ Finset.range (spans i), dyadic splineWords (6 * (rowField i 2 + j) + k) * angularBasis i j θ

/-- The explicit wall term of the interior stream. -/
def wallF (ξ θ : ℝ) : ℝ := (1 + 2 * ξ) * Real.exp (-ξ) * Real.sin θ

/-- The algebra of `interiorC_eq`, with the data abstracted. -/
lemma sum_poly_swap (I : Finset ℕ) (J : ℕ → Finset ℕ) (b : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (d : ℕ → ℕ → ℕ → ℝ)
    (w : ℂ) :
    ∑ i ∈ I, (b i : ℂ) * ∑ j ∈ J i, (∑ k ∈ Finset.range 6, (d i j k : ℂ) * w ^ k) * (a i j : ℂ) =
      ∑ k ∈ Finset.range 6, w ^ k * ((∑ i ∈ I, b i * ∑ j ∈ J i, d i j k * a i j : ℝ) : ℂ) := by
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem interiorC_eq (z : ℂ) (ξ θ : ℝ) :
    interiorC z ξ θ =
      ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k * (interiorK k ξ θ : ℂ) - (wallF ξ θ : ℂ) :=
  congrArg (· - (wallF ξ θ : ℂ)) (sum_poly_swap (Finset.Ico 2 186) (fun i => Finset.range (spans i))
    (fun i => basis radialKnot ξ 12 i) (fun i j => angularBasis i j θ)
    (fun i j k => dyadic splineWords (6 * (rowField i 2 + j) + k)) (z - (center : ℂ)))

lemma tame_interiorK (k : ℕ) : Tame 0 (fun q : ℝ × ℝ => interiorK k q.1 q.2) :=
  Tame.sum _ fun i _ => Tame.of_eq (add_zero 0) ((Tame.pw_fst (spl_radial i).toPw1).mul
    (Tame.sum _ fun j _ => (Tame.pw_snd (spl_angular i j).toPw1).const_mul _))

lemma tame_wallF : Tame 1 (fun q : ℝ × ℝ => wallF q.1 q.2) := by
  have h1 : Tame 1 (fun q : ℝ × ℝ => 1 + 2 * q.1) :=
    ((Tame.const (1 : ℝ)).mono zero_le_one).add (Tame.fst.const_mul 2)
  have h2 : Tame (-1) (fun q : ℝ × ℝ => exp (-q.1)) :=
    (Tame.expFst (-1)).congr fun q _ => by rw [neg_one_mul]
  have h3 : Tame 0 (fun q : ℝ × ℝ => sin q.2) :=
    Tame.comp good_sin le_rfl Tame.snd fun q hq => hq.2.1.le
  exact ((Tame.of_eq (by norm_num) ((h1.mul h2).mul h3)).mono zero_le_one).congr fun q _ => rfl

/-- **The interior part of `BaseHolo`.** Off a finite set of lines independent of z, the (ξ, θ)-derivative of
the complex interior stream is entire in z and bounded on every disc |z − l| < R, uniformly in the point up to the
factor e^ξ. -/
theorem interior_holo (l R : ℝ) :
    ∃ Kξ Kθ : Finset ℝ, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ q ∈ strip, q.1 ∉ Kξ → q.2 ∉ Kθ → ∀ v : ℝ × ℝ,
      (∀ z : ℂ, DifferentiableAt ℝ (fun p : ℝ × ℝ => interiorC z p.1 p.2) q) ∧
      Differentiable ℂ (fun z : ℂ => fderiv ℝ (fun p : ℝ × ℝ => interiorC z p.1 p.2) q v) ∧
      ∀ z ∈ ball (l : ℂ) R,
        ‖fderiv ℝ (fun p : ℝ × ℝ => interiorC z p.1 p.2) q v‖ ≤ (A + B * exp q.1) * ‖v‖ := by
  have hT := fun k => tame_interiorK k
  choose Kξ Kθ C hC hT using hT
  obtain ⟨Wξ, Wθ, Cw, hCw, hW⟩ := tame_wallF
  set ρ : ℝ := R + |l - center| with hρ
  refine ⟨(Finset.range 6).biUnion Kξ ∪ Wξ, (Finset.range 6).biUnion Kθ ∪ Wθ,
    ∑ k ∈ Finset.range 6, |ρ| ^ k * C k, Cw,
    Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hC k), hCw, ?_⟩
  intro q hq h1 h2 v
  have hk : ∀ k ∈ Finset.range 6, q.1 ∉ Kξ k ∧ q.2 ∉ Kθ k := fun k hk => by
    refine ⟨fun h => h1 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, hk, h⟩)),
      fun h => h2 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, hk, h⟩))⟩
  have hw1 : q.1 ∉ Wξ := fun h => h1 (Finset.mem_union_right _ h)
  have hw2 : q.2 ∉ Wθ := fun h => h2 (Finset.mem_union_right _ h)
  obtain ⟨dW, -, DW⟩ := hW q hq hw1 hw2
  -- the derivative of the polynomial form
  have hI : ∀ k ∈ Finset.range 6, HasFDerivAt (fun p : ℝ × ℝ => ((interiorK k p.1 p.2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun p : ℝ × ℝ => interiorK k p.1 p.2) q)) q := fun k hk' =>
    Complex.ofRealCLM.hasFDerivAt.comp q ((hT k q hq (hk k hk').1 (hk k hk').2).1).hasFDerivAt
  have hWd : HasFDerivAt (fun p : ℝ × ℝ => ((wallF p.1 p.2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun p : ℝ × ℝ => wallF p.1 p.2) q)) q :=
    Complex.ofRealCLM.hasFDerivAt.comp q dW.hasFDerivAt
  have hF : ∀ z : ℂ, HasFDerivAt (fun p : ℝ × ℝ => interiorC z p.1 p.2)
      (∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k •
          Complex.ofRealCLM.comp (fderiv ℝ (fun p : ℝ × ℝ => interiorK k p.1 p.2) q) -
        Complex.ofRealCLM.comp (fderiv ℝ (fun p : ℝ × ℝ => wallF p.1 p.2) q)) q := fun z => by
    have e : (fun p : ℝ × ℝ => interiorC z p.1 p.2) = fun p =>
        ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k * ((interiorK k p.1 p.2 : ℝ) : ℂ) -
          ((wallF p.1 p.2 : ℝ) : ℂ) := funext fun p => interiorC_eq z p.1 p.2
    rw [e]
    exact (HasFDerivAt.sum fun k hk' => (hI k hk').const_mul _).sub hWd
  have hval : ∀ z : ℂ, fderiv ℝ (fun p : ℝ × ℝ => interiorC z p.1 p.2) q v =
      ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k *
          ((fderiv ℝ (fun p : ℝ × ℝ => interiorK k p.1 p.2) q v : ℝ) : ℂ) -
        ((fderiv ℝ (fun p : ℝ × ℝ => wallF p.1 p.2) q v : ℝ) : ℂ) := fun z => by
    rw [(hF z).fderiv]
    simp
  refine ⟨fun z => (hF z).differentiableAt, ?_, ?_⟩
  · have e : (fun z : ℂ => fderiv ℝ (fun p : ℝ × ℝ => interiorC z p.1 p.2) q v) = fun z =>
        ∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k *
            ((fderiv ℝ (fun p : ℝ × ℝ => interiorK k p.1 p.2) q v : ℝ) : ℂ) -
          ((fderiv ℝ (fun p : ℝ × ℝ => wallF p.1 p.2) q v : ℝ) : ℂ) := funext hval
    rw [e]
    fun_prop
  · intro z hz
    rw [hval z]
    have hzc : ‖z - (center : ℂ)‖ ≤ |ρ| := by
      have h1' : ‖z - (l : ℂ)‖ < R := by rw [← dist_eq_norm]; exact hz
      have h2' : ‖(l : ℂ) - (center : ℂ)‖ = |l - center| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc ‖z - (center : ℂ)‖ = ‖(z - (l : ℂ)) + ((l : ℂ) - (center : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (l : ℂ)‖ + ‖(l : ℂ) - (center : ℂ)‖ := norm_add_le _ _
        _ ≤ ρ := by rw [h2', hρ]; linarith
        _ ≤ |ρ| := le_abs_self _
    have hDk : ∀ k ∈ Finset.range 6,
        ‖(z - (center : ℂ)) ^ k * ((fderiv ℝ (fun p : ℝ × ℝ => interiorK k p.1 p.2) q v : ℝ) : ℂ)‖ ≤
          |ρ| ^ k * C k * ‖v‖ := fun k hk' => by
      obtain ⟨-, -, D⟩ := hT k q hq (hk k hk').1 (hk k hk').2
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzc k) ?_ (abs_nonneg _)
        (pow_nonneg (abs_nonneg _) _)
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (fun p : ℝ × ℝ => interiorK k p.1 p.2) q).le_opNorm v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using D
    have hWv : ‖((fderiv ℝ (fun p : ℝ × ℝ => wallF p.1 p.2) q v : ℝ) : ℂ)‖ ≤ Cw * exp q.1 * ‖v‖ := by
      rw [Complex.norm_real]
      refine ((fderiv ℝ (fun p : ℝ × ℝ => wallF p.1 p.2) q).le_opNorm v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using DW
    calc _ ≤ ‖∑ k ∈ Finset.range 6, (z - (center : ℂ)) ^ k *
            ((fderiv ℝ (fun p : ℝ × ℝ => interiorK k p.1 p.2) q v : ℝ) : ℂ)‖ +
          ‖((fderiv ℝ (fun p : ℝ × ℝ => wallF p.1 p.2) q v : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ ∑ k ∈ Finset.range 6, |ρ| ^ k * C k * ‖v‖ + Cw * exp q.1 * ‖v‖ :=
          add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hDk)) hWv
      _ = ((∑ k ∈ Finset.range 6, |ρ| ^ k * C k) + Cw * exp q.1) * ‖v‖ := by
          rw [add_mul, Finset.sum_mul]

/-! ## The derivative of the complex error function

First input of the explicit chain-rule route to the exterior part (Round 6): erfC is entire with
erfC′(w) = (2/√π) e^{−w²}. Proof: differentiate ∫₀¹ e^{−(sw)²} ds under the integral (dominated on a ball), then
w ↦ w · that integral has derivative ∫₀¹ (1 − 2s²w²) e^{−(sw)²} ds = [s e^{−(sw)²}]₀¹ = e^{−w²}. -/

/-- The integrand of erfC and its w-derivative. -/
def gI (w : ℂ) (s : ℝ) : ℂ := Complex.exp (-(((s : ℂ) * w) ^ 2))
def gI' (w : ℂ) (s : ℝ) : ℂ := Complex.exp (-(((s : ℂ) * w) ^ 2)) * (-(2 * ((s : ℂ) * w) * (s : ℂ)))

lemma hasDerivAt_gI (s : ℝ) (w : ℂ) : HasDerivAt (fun x => gI x s) (gI' w s) w := by
  have h1 : HasDerivAt (fun x : ℂ => (s : ℂ) * x) (s : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (s : ℂ)
  have h2 := (h1.mul h1).neg.cexp
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · simp only [gI', Pi.mul_apply, Pi.neg_apply]; ring_nf
  · simp only [gI, Pi.mul_apply, Pi.neg_apply]; ring_nf

lemma continuous_gI (w : ℂ) : Continuous (gI w) := by unfold gI; fun_prop
lemma continuous_gI' (w : ℂ) : Continuous (gI' w) := by unfold gI'; fun_prop

lemma hasDerivAt_intG (w₀ : ℂ) :
    HasDerivAt (fun w => ∫ s in (0 : ℝ)..1, gI w s) (∫ s in (0 : ℝ)..1, gI' w₀ s) w₀ := by
  set ρ : ℝ := ‖w₀‖ + 1
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ∀ x ∈ Metric.ball w₀ 1, ‖gI' x s‖ ≤ 2 * ρ * Real.exp (ρ ^ 2) := by
    intro s hs x hx
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    have hx' : ‖x‖ ≤ ρ := by
      have := norm_le_norm_add_norm_sub' x w₀
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith
    have hsx : ‖(s : ℂ) * x‖ ≤ ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [norm_nonneg x]
    have hsn : ‖(s : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1
    have he : ‖Complex.exp (-(((s : ℂ) * x) ^ 2))‖ ≤ Real.exp (ρ ^ 2) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hsx 2
    have hr0 : 0 ≤ ρ := by positivity
    calc ‖gI' x s‖ = ‖Complex.exp (-(((s : ℂ) * x) ^ 2))‖ * (2 * ‖(s : ℂ) * x‖ * ‖(s : ℂ)‖) := by
          simp only [gI', norm_mul, norm_neg, Complex.norm_ofNat]
      _ ≤ Real.exp (ρ ^ 2) * (2 * ρ * 1) := by
          gcongr
      _ = 2 * ρ * Real.exp (ρ ^ 2) := by ring
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1) (F := gI) (F' := gI') (x₀ := w₀)
    (bound := fun _ => 2 * ρ * Real.exp (ρ ^ 2)) (Metric.ball_mem_nhds w₀ one_pos)
    (Filter.Eventually.of_forall fun x => (continuous_gI x).aestronglyMeasurable)
    ((continuous_gI w₀).intervalIntegrable 0 1) (continuous_gI' w₀).aestronglyMeasurable
    (MeasureTheory.ae_of_all _ hb) intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun s _ x _ => hasDerivAt_gI s x)
  exact h.2

/-- **erfC is entire, erfC′(w) = (2/√π) e^{−w²}.** -/
theorem hasDerivAt_erfC (w : ℂ) :
    HasDerivAt erfC (((2 / √π : ℝ) : ℂ) * Complex.exp (-(w ^ 2))) w := by
  have hI := hasDerivAt_intG w
  have hP := ((hasDerivAt_id w).mul hI).const_mul (((2 / √π : ℝ) : ℂ))
  have hE : (fun x => ((2 / √π : ℝ) : ℂ) * (id x * ∫ s in (0 : ℝ)..1, gI x s)) = erfC := by
    funext x; simp only [erfC, gI, id, mul_assoc]
  have hP' : HasDerivAt erfC (((2 / √π : ℝ) : ℂ) * ((1 * ∫ s in (0 : ℝ)..1, gI w s) +
      id w * ∫ s in (0 : ℝ)..1, gI' w s)) w :=
    hP.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (congrFun hE x).symm)
  refine hP'.congr_deriv ?_
  -- FTC for s ↦ s e^{−(sw)²}
  have hG : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s : ℂ) * gI w s) (gI w s + w * gI' w s) s := by
    intro s _
    have hc : HasDerivAt (fun u : ℂ => u * Complex.exp (-((u * w) ^ 2)))
        (Complex.exp (-(((s : ℂ) * w) ^ 2)) + (s : ℂ) * (Complex.exp (-(((s : ℂ) * w) ^ 2)) *
          (-(2 * ((s : ℂ) * w) * w)))) (s : ℂ) := by
      have h1 : HasDerivAt (fun u : ℂ => u * w) w (s : ℂ) := by
        simpa using (hasDerivAt_id (s : ℂ)).mul_const w
      have h2 := (h1.mul h1).neg.cexp
      refine (((hasDerivAt_id (s : ℂ)).mul h2).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => ?_)
      · simp only [id, Pi.mul_apply, Pi.neg_apply]; ring_nf
      · simp only [id, Pi.mul_apply, Pi.neg_apply]; ring_nf
    refine hc.comp_ofReal.congr_deriv ?_
    simp only [gI, gI']
    ring
  have hint : IntervalIntegrable (fun s => gI w s + w * gI' w s) MeasureTheory.volume 0 1 :=
    ((continuous_gI w).add (continuous_const.mul (continuous_gI' w))).intervalIntegrable 0 1
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  rw [intervalIntegral.integral_add (f := fun s => gI w s) (g := fun s => w * gI' w s)
    ((continuous_gI w).intervalIntegrable 0 1)
    ((continuous_const.mul (continuous_gI' w)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at hF
  simp only [id, one_mul]
  rw [hF]
  simp [gI]

lemma differentiable_erfC : Differentiable ℂ erfC := fun w => (hasDerivAt_erfC w).differentiableAt

lemma deriv_erfC (w : ℂ) : deriv erfC w = ((2 / √π : ℝ) : ℂ) * Complex.exp (-(w ^ 2)) :=
  (hasDerivAt_erfC w).deriv

/-- The derivative of erfC is bounded by 2/√π where Re w² ≥ 0 (in particular on the exterior sector). -/
lemma norm_deriv_erfC_le {w : ℂ} (hw : 0 ≤ (w ^ 2).re) : ‖deriv erfC w‖ ≤ 2 / √π := by
  rw [deriv_erfC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / √π), Complex.norm_exp, Complex.neg_re]
  have : Real.exp (-(w ^ 2).re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  calc 2 / √π * Real.exp (-(w ^ 2).re) ≤ 2 / √π * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 / √π := mul_one _

/-- √z (principal) is holomorphic on Re z > 0. -/
lemma differentiableOn_sqrtC : DifferentiableOn ℂ sqrtC {z : ℂ | 0 < z.re} := fun _ hz =>
  ((differentiableAt_id.cpow_const (Or.inl hz))).differentiableWithinAt

/-- z ↦ erfC(√z · c) for real c is holomorphic on Re z > 0: the basic exterior building block. -/
lemma differentiableOn_erfC_sqrtC_mul (c : ℝ) :
    DifferentiableOn ℂ (fun z => erfC (sqrtC z * (c : ℂ))) {z : ℂ | 0 < z.re} :=
  differentiable_erfC.comp_differentiableOn (differentiableOn_sqrtC.mul_const _)

/-! ## The holomorphic-in-z `Tame` calculus (Round 7) -/

/-- On a set U of parameters: off finitely many z-free lines of the strip, for every z ∈ U, q ↦ F z q is
differentiable; z ↦ F z q and z ↦ D_q F z (q) v are holomorphic on U; and ‖F z q‖, ‖D_q F z q‖ ≤ C e^{aξ}. -/
def TameH (U : Set ℂ) (a : ℝ) (F : ℂ → ℝ × ℝ → ℂ) : Prop :=
  ∃ Kξ Kθ : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ strip, q.1 ∉ Kξ → q.2 ∉ Kθ →
    DifferentiableOn ℂ (fun z => F z q) U ∧ (∀ v, DifferentiableOn ℂ (fun z => fderiv ℝ (F z) q v) U) ∧
    ∀ z ∈ U, DifferentiableAt ℝ (F z) q ∧ ‖F z q‖ ≤ C * exp (a * q.1) ∧
      ‖fderiv ℝ (F z) q‖ ≤ C * exp (a * q.1)

namespace TameH
variable {U : Set ℂ}

lemma congr {a : ℝ} {F G : ℂ → ℝ × ℝ → ℂ} (h : ∀ z q, F z q = G z q) (hF : TameH U a F) :
    TameH U a G := by
  have e : F = G := funext fun z => funext fun q => h z q
  exact e ▸ hF

lemma add {a : ℝ} {F G : ℂ → ℝ × ℝ → ℂ} (hF : TameH U a F) (hG : TameH U a G) :
    TameH U a (fun z q => F z q + G z q) := by
  obtain ⟨K1, L1, C1, hC1, h1⟩ := hF
  obtain ⟨K2, L2, C2, hC2, h2⟩ := hG
  refine ⟨K1 ∪ K2, L1 ∪ L2, C1 + C2, add_nonneg hC1 hC2, fun q hq hk hl => ?_⟩
  simp only [Finset.mem_union, not_or] at hk hl
  obtain ⟨f1, g1, b1⟩ := h1 q hq hk.1 hl.1
  obtain ⟨f2, g2, b2⟩ := h2 q hq hk.2 hl.2
  have hd : ∀ z ∈ U, fderiv ℝ (fun q => F z q + G z q) q = fderiv ℝ (F z) q + fderiv ℝ (G z) q :=
    fun z hz => ((b1 z hz).1.hasFDerivAt.add (b2 z hz).1.hasFDerivAt).fderiv
  refine ⟨f1.add f2, fun v => ((g1 v).add (g2 v)).congr fun z hz => by rw [hd z hz]; rfl,
    fun z hz => ?_⟩
  obtain ⟨d1, v1, D1⟩ := b1 z hz
  obtain ⟨d2, v2, D2⟩ := b2 z hz
  refine ⟨d1.add d2, (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add v1 v2), ?_⟩
  rw [hd z hz]
  exact (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add D1 D2)

lemma mul {a b : ℝ} {F G : ℂ → ℝ × ℝ → ℂ} (hF : TameH U a F) (hG : TameH U b G) :
    TameH U (a + b) (fun z q => F z q * G z q) := by
  obtain ⟨K1, L1, C1, hC1, h1⟩ := hF
  obtain ⟨K2, L2, C2, hC2, h2⟩ := hG
  refine ⟨K1 ∪ K2, L1 ∪ L2, 2 * (C1 * C2), by positivity, fun q hq hk hl => ?_⟩
  simp only [Finset.mem_union, not_or] at hk hl
  obtain ⟨f1, g1, b1⟩ := h1 q hq hk.1 hl.1
  obtain ⟨f2, g2, b2⟩ := h2 q hq hk.2 hl.2
  have hd : ∀ z ∈ U, fderiv ℝ (fun q => F z q * G z q) q =
      F z q • fderiv ℝ (G z) q + G z q • fderiv ℝ (F z) q :=
    fun z hz => ((b1 z hz).1.hasFDerivAt.mul (b2 z hz).1.hasFDerivAt).fderiv
  refine ⟨f1.mul f2, fun v => ((f1.mul (g2 v)).add (f2.mul (g1 v))).congr fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [hd z hz]; simp [smul_eq_mul]
  obtain ⟨d1, v1, D1⟩ := b1 z hz
  obtain ⟨d2, v2, D2⟩ := b2 z hz
  have hE : exp ((a + b) * q.1) = exp (a * q.1) * exp (b * q.1) := by rw [add_mul, exp_add]
  have ea := (exp_pos (a * q.1)).le
  have eb := (exp_pos (b * q.1)).le
  have n1 := norm_nonneg (F z q)
  have n2 := norm_nonneg (G z q)
  have m1 := norm_nonneg (fderiv ℝ (F z) q)
  have m2 := norm_nonneg (fderiv ℝ (G z) q)
  have P : 0 ≤ C1 * C2 * (exp (a * q.1) * exp (b * q.1)) := by positivity
  refine ⟨d1.mul d2, ?_, ?_⟩
  · rw [norm_mul, hE]
    have : ‖F z q‖ * ‖G z q‖ ≤ (C1 * exp (a * q.1)) * (C2 * exp (b * q.1)) :=
      mul_le_mul v1 v2 n2 (by positivity)
    nlinarith
  · rw [hd z hz, hE]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_smul_clm_le _ _) (norm_smul_clm_le _ _)).trans ?_
    have u1 : ‖F z q‖ * ‖fderiv ℝ (G z) q‖ ≤ (C1 * exp (a * q.1)) * (C2 * exp (b * q.1)) :=
      mul_le_mul v1 D2 m2 (by positivity)
    have u2 : ‖G z q‖ * ‖fderiv ℝ (F z) q‖ ≤ (C2 * exp (b * q.1)) * (C1 * exp (a * q.1)) :=
      mul_le_mul v2 D1 m1 (by positivity)
    nlinarith

lemma mono {a b : ℝ} {F : ℂ → ℝ × ℝ → ℂ} (hab : a ≤ b) (hF : TameH U a F) : TameH U b F := by
  obtain ⟨K, L, C, hC, h⟩ := hF
  refine ⟨K, L, C, hC, fun q hq h1 h2 => ?_⟩
  obtain ⟨f, g, bd⟩ := h q hq h1 h2
  have he : exp (a * q.1) ≤ exp (b * q.1) := exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hq.1.le)
  refine ⟨f, g, fun z hz => ?_⟩
  obtain ⟨d, v, D⟩ := bd z hz
  exact ⟨d, v.trans (mul_le_mul_of_nonneg_left he hC), D.trans (mul_le_mul_of_nonneg_left he hC)⟩

lemma of_eq {a b : ℝ} {F : ℂ → ℝ × ℝ → ℂ} (h : a = b) (hF : TameH U a F) : TameH U b F := h ▸ hF

lemma zero (a : ℝ) : TameH U a (fun _ _ => 0) := by
  refine ⟨∅, ∅, 0, le_rfl, fun q _ _ _ => ⟨differentiableOn_const _, fun v => ?_, fun z _ => ?_⟩⟩
  · simp only [fderiv_const_apply]; exact differentiableOn_const _
  · refine ⟨differentiableAt_const _, by simp, by simp⟩

lemma sum {ι : Type*} (s : Finset ι) {a : ℝ} {F : ι → ℂ → ℝ × ℝ → ℂ}
    (h : ∀ i ∈ s, TameH U a (F i)) : TameH U a (fun z q => ∑ i ∈ s, F i z q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TameH.zero (U := U) a
  | insert j s hj ih =>
    have := (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.congr fun z q => by rw [Finset.sum_insert hj]

/-- A z-free real `Tame` function. -/
lemma ofTame {a : ℝ} {f : ℝ × ℝ → ℝ} (hf : Tame a f) : TameH U a (fun _ q => (f q : ℂ)) := by
  obtain ⟨K, L, C, hC, h⟩ := hf.ofReal
  refine ⟨K, L, C, hC, fun q hq h1 h2 => ⟨differentiableOn_const _, fun v => differentiableOn_const _,
    fun z _ => h q hq h1 h2⟩⟩

/-- A z-only coefficient, holomorphic and bounded by M on U. -/
lemma coeff {c : ℂ → ℂ} {M : ℝ} (hc : DifferentiableOn ℂ c U) (hM : ∀ z ∈ U, ‖c z‖ ≤ M) :
    TameH U 0 (fun z _ => c z) := by
  refine ⟨∅, ∅, max M 0, le_max_right _ _, fun q _ _ _ => ⟨hc, fun v => ?_, fun z hz => ?_⟩⟩
  · simp only [fderiv_const_apply]; exact differentiableOn_const _
  · refine ⟨differentiableAt_const _, ?_, ?_⟩
    · rw [zero_mul, exp_zero, mul_one]; exact (hM z hz).trans (le_max_left _ _)
    · simp

end TameH

/-- `interior_holo` as an instance: the complex interior stream is `TameH` of order 1 on every disc. -/
theorem tameH_interior (l R : ℝ) :
    TameH (ball (l : ℂ) R) 1 (fun z q => interiorC z q.1 q.2) := by
  set ρ : ℝ := |R| + |l - center|
  have hc : ∀ k : ℕ, TameH (ball (l : ℂ) R) 0 (fun z _ => (z - (center : ℂ)) ^ k) := fun k =>
    TameH.coeff (M := ρ ^ k) (by fun_prop) fun z hz => by
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
      have h1 : ‖z - (l : ℂ)‖ < R := by rw [← dist_eq_norm]; exact hz
      have h2 : ‖(l : ℂ) - (center : ℂ)‖ = |l - center| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc ‖z - (center : ℂ)‖ = ‖(z - (l : ℂ)) + ((l : ℂ) - (center : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (l : ℂ)‖ + ‖(l : ℂ) - (center : ℂ)‖ := norm_add_le _ _
        _ ≤ ρ := by rw [h2]; linarith [le_abs_self R]
  have hs := TameH.sum (U := ball (l : ℂ) R) (Finset.range 6) (a := 1) fun k _ =>
    TameH.of_eq (zero_add 1)
      ((hc k).mul (TameH.ofTame (tame_interiorK k) |>.mono zero_le_one))
  have hw := TameH.ofTame (U := ball (l : ℂ) R) tame_wallF
  have hneg := TameH.of_eq (zero_add 1) ((TameH.coeff (U := ball (l : ℂ) R) (c := fun _ => (-1 : ℂ))
    (M := 1) (differentiableOn_const _) fun _ _ => by simp).mul hw)
  exact (hs.add hneg).congr fun z q => by rw [interiorC_eq]; ring

/-- **Sector composition.** H entire with ‖H‖ ≤ MH and ‖H′‖ ≤ MH' on the sector a₀‖w‖² ≤ Re w²; s holomorphic
and bounded by S₀ on U with every real multiple of s z in the sector; g a real `Tame b` function, b ≥ 0. Then
(z, q) ↦ H(s z · g q) is `TameH U b`, with D_q = H′(s z g q) · s z · Dg. -/
theorem TameH.comp_sector {U : Set ℂ} {H s : ℂ → ℂ} {g : ℝ × ℝ → ℝ} {a₀ MH MH' S₀ b : ℝ}
    (hH : Differentiable ℂ H)
    (hHb : ∀ w : ℂ, a₀ * ‖w‖ ^ 2 ≤ (w ^ 2).re → ‖H w‖ ≤ MH ∧ ‖deriv H w‖ ≤ MH')
    (hs : DifferentiableOn ℂ s U) (hS : ∀ z ∈ U, ‖s z‖ ≤ S₀)
    (hsec : ∀ z ∈ U, ∀ r : ℝ, a₀ * ‖s z * r‖ ^ 2 ≤ ((s z * r) ^ 2).re)
    (hb : 0 ≤ b) (hg : Tame b g) :
    TameH U b (fun z q => H (s z * (g q : ℂ))) := by
  obtain ⟨K, L, C, hC, h⟩ := hg
  have hH' : Differentiable ℂ (deriv H) := by
    have := hH.differentiableOn.deriv isOpen_univ
    exact differentiableOn_univ.1 this
  set K0 : ℝ := max MH 0 + max MH' 0 * max S₀ 0 * C
  refine ⟨K, L, K0, by positivity, fun q hq h1 h2 => ?_⟩
  obtain ⟨dg, -, Dg⟩ := h q hq h1 h2
  have he : 1 ≤ exp (b * q.1) := one_le_exp_iff.2 (mul_nonneg hb hq.1.le) |>.trans' le_rfl
  have hin : ∀ z, HasFDerivAt (fun q => s z * ((g q : ℝ) : ℂ))
      (s z • Complex.ofRealCLM.comp (fderiv ℝ g q)) q := fun z =>
    (Complex.ofRealCLM.hasFDerivAt.comp q dg.hasFDerivAt).const_mul (s z)
  have hF : ∀ z, HasFDerivAt (fun q => H (s z * ((g q : ℝ) : ℂ)))
      (deriv H (s z * (g q : ℂ)) • (s z • Complex.ofRealCLM.comp (fderiv ℝ g q))) q := fun z =>
    (hH _).hasDerivAt.comp_hasFDerivAt q (hin z)
  have hval : ∀ z v, fderiv ℝ (fun q => H (s z * ((g q : ℝ) : ℂ))) q v =
      deriv H (s z * (g q : ℂ)) * (s z * ((fderiv ℝ g q v : ℝ) : ℂ)) := fun z v => by
    rw [(hF z).fderiv]; simp [smul_eq_mul]
  refine ⟨hH.comp_differentiableOn (hs.mul_const _), fun v => ?_, fun z hz => ?_⟩
  · refine (DifferentiableOn.mul (hH'.comp_differentiableOn (hs.mul_const _))
      (hs.mul_const _)).congr fun z _ => hval z v
  refine ⟨(hF z).differentiableAt, ?_, ?_⟩
  · obtain ⟨b1, -⟩ := hHb _ (hsec z hz (g q))
    calc ‖H (s z * (g q : ℂ))‖ ≤ K0 := b1.trans ((le_max_left _ _).trans
          (le_add_of_nonneg_right (by positivity)))
      _ ≤ K0 * exp (b * q.1) := le_mul_of_one_le_right (by positivity) he
  · obtain ⟨-, b2⟩ := hHb _ (hsec z hz (g q))
    rw [(hF z).fderiv]
    have hL : ‖Complex.ofRealCLM.comp (fderiv ℝ g q)‖ ≤ C * exp (b * q.1) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [Complex.ofRealCLM_norm, one_mul]; exact Dg)
    calc ‖deriv H (s z * (g q : ℂ)) • (s z • Complex.ofRealCLM.comp (fderiv ℝ g q))‖
        ≤ ‖deriv H (s z * (g q : ℂ))‖ * (‖s z‖ * ‖Complex.ofRealCLM.comp (fderiv ℝ g q)‖) :=
          (norm_smul_clm_le _ _).trans (mul_le_mul_of_nonneg_left (norm_smul_clm_le _ _) (norm_nonneg _))
      _ ≤ max MH' 0 * (max S₀ 0 * (C * exp (b * q.1))) := by
          gcongr
          · exact b2.trans (le_max_left _ _)
          · exact (hS z hz).trans (le_max_left _ _)
      _ = max MH' 0 * max S₀ 0 * C * exp (b * q.1) := by ring
      _ ≤ K0 * exp (b * q.1) := by
          gcongr
          exact le_add_of_nonneg_left (le_max_right _ _)

/-- **The erfC leaf.** On a disc |z − l| < R with 0 < R < l, (z, q) ↦ erfC(√z · θ/(2t)), t = e^{−ξ/2}, is
`TameH` of order 1/2 (sector constant a₀ = (l − R)/(l + R)). -/
theorem tameH_erfC_leaf {l R : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH (ball (l : ℂ) R) (1 / 2)
      (fun z q => erfC (sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ))) := by
  have hl : 0 < l := hR.trans hRl
  set a₀ : ℝ := (l - R) / (l + R)
  have ha₀ : 0 < a₀ := div_pos (by linarith) (by linarith)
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
      a₀ * ‖sqrtC z * r‖ ^ 2 ≤ ((sqrtC z * r) ^ 2).re := fun z hz r => by
    obtain ⟨h1, h2⟩ := hre z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1; linarith
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [re_sq_sqrtC_mul z hz0 r]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by linarith) hn]
    nlinarith [norm_nonneg z]
  have hHb : ∀ w : ℂ, a₀ * ‖w‖ ^ 2 ≤ (w ^ 2).re → ‖erfC w‖ ≤ 1 / √a₀ ∧ ‖deriv erfC w‖ ≤ 2 / √π :=
    fun w hw => ⟨norm_erfC_le_of_re w ha₀ hw,
      norm_deriv_erfC_le (le_trans (by positivity) hw)⟩
  have hsd : DifferentiableOn ℂ sqrtC (ball (l : ℂ) R) :=
    differentiableOn_sqrtC.mono fun z hz => show 0 < z.re by linarith [(hre z hz).1]
  have hS : ∀ z ∈ ball (l : ℂ) R, ‖sqrtC z‖ ≤ l + R + 1 := fun z hz => by
    have hn : ‖sqrtC z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, sqrtC_sq]
    nlinarith [(hre z hz).2, norm_nonneg (sqrtC z)]
  have hg : Tame (1 / 2) (fun q : ℝ × ℝ => q.2 / (2 * exp (-q.1 / 2))) :=
    (tame_y 1).congr fun q _ => by rw [Real.sqrt_one, one_mul]
  exact TameH.comp_sector differentiable_erfC hHb hsd hS hsec (by norm_num) hg

/-- The general sqrt-sector leaf: any entire H bounded with its derivative on the sector
a₀‖w‖² ≤ Re w², a₀ = (l − R)/(l + R), gives (z, q) ↦ H(√z · θ/(2t)) TameH of order 1/2 on the disc. -/
theorem tameH_sqrt_leaf {l R : ℝ} (hR : 0 < R) (hRl : R < l) {H : ℂ → ℂ} {MH MH' : ℝ}
    (hH : Differentiable ℂ H)
    (hHb : ∀ w : ℂ, (l - R) / (l + R) * ‖w‖ ^ 2 ≤ (w ^ 2).re → ‖H w‖ ≤ MH ∧ ‖deriv H w‖ ≤ MH') :
    TameH (ball (l : ℂ) R) (1 / 2)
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
  have hg : Tame (1 / 2) (fun q : ℝ × ℝ => q.2 / (2 * exp (-q.1 / 2))) :=
    (tame_y 1).congr fun q _ => by rw [Real.sqrt_one, one_mul]
  exact TameH.comp_sector hH hHb hsd hS hsec (by norm_num) hg

/-- (1 + ‖w‖⁴)‖e^{−w²}‖ ≤ 1 + 2/a² on the sector a‖w‖² ≤ Re w². -/
lemma gauss_sector_le {a : ℝ} (ha : 0 < a) (w : ℂ) (hw : a * ‖w‖ ^ 2 ≤ (w ^ 2).re) :
    (1 + ‖w‖ ^ 4) * ‖Complex.exp (-w ^ 2)‖ ≤ 1 + 2 / a ^ 2 := by
  rw [Complex.norm_exp, Complex.neg_re]
  set x := ‖w‖
  have hy : 0 ≤ a * x ^ 2 := by positivity
  have he : Real.exp (-(w ^ 2).re) ≤ Real.exp (-(a * x ^ 2)) := Real.exp_le_exp.2 (by linarith)
  have hq := Real.quadratic_le_exp_of_nonneg hy
  have hpos := Real.exp_pos (-(a * x ^ 2))
  have hmul : Real.exp (a * x ^ 2) * Real.exp (-(a * x ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : Real.exp (-(a * x ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : x ^ 4 * Real.exp (-(a * x ^ 2)) ≤ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc x ^ 4 * Real.exp (-(a * x ^ 2)) * a ^ 2
        = 2 * ((a * x ^ 2) ^ 2 / 2 * Real.exp (-(a * x ^ 2))) := by ring
      _ ≤ 2 * (Real.exp (a * x ^ 2) * Real.exp (-(a * x ^ 2))) := by
          have : (a * x ^ 2) ^ 2 / 2 ≤ Real.exp (a * x ^ 2) := by linarith
          nlinarith
      _ = 2 := by rw [hmul, mul_one]
  calc (1 + x ^ 4) * Real.exp (-(w ^ 2).re) ≤ (1 + x ^ 4) * Real.exp (-(a * x ^ 2)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = Real.exp (-(a * x ^ 2)) + x ^ 4 * Real.exp (-(a * x ^ 2)) := by ring
    _ ≤ 1 + 2 / a ^ 2 := add_le_add h1 h2

lemma hasDerivAt_gauss (w : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (-w ^ 2)) (-(2 * w) * Complex.exp (-w ^ 2)) w := by
  have h1 : HasDerivAt (fun w : ℂ => -w ^ 2) (-(2 * w)) w := by
    have h := ((hasDerivAt_id' w).mul (hasDerivAt_id' w)).const_mul (-1 : ℂ)
    convert h using 1
    all_goals first | rfl | (funext y; simp only [Pi.mul_apply]; ring) | ring
  exact h1.cexp.congr_deriv (by ring)

lemma hasDerivAt_xgauss (w : ℂ) :
    HasDerivAt (fun w : ℂ => w * Complex.exp (-w ^ 2)) ((1 - 2 * w ^ 2) * Complex.exp (-w ^ 2)) w := by
  exact ((hasDerivAt_id' w).mul (hasDerivAt_gauss w)).congr_deriv (by ring)

/-- The Gaussian leaf: (z, q) ↦ exp(−(√z θ/(2t))²) is TameH of order 1/2 on the disc. -/
theorem tameH_gauss_leaf {l R : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH (ball (l : ℂ) R) (1 / 2)
      (fun z q => Complex.exp (-(sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ)) ^ 2)) := by
  have ha : 0 < (l - R) / (l + R) := div_pos (by linarith) (by linarith)
  refine tameH_sqrt_leaf hR hRl (MH := 1 + 2 / ((l - R) / (l + R)) ^ 2)
    (MH' := 2 * (1 + 2 / ((l - R) / (l + R)) ^ 2)) (fun w => (hasDerivAt_gauss w).differentiableAt)
    fun w hw => ?_
  have hb := gauss_sector_le ha w hw
  have hx : ‖w‖ ≤ 1 + ‖w‖ ^ 4 := by
    nlinarith [sq_nonneg (‖w‖ ^ 2 - 1 / 2), sq_nonneg (‖w‖ - 1 / 2)]
  have hn := norm_nonneg (Complex.exp (-w ^ 2))
  refine ⟨by nlinarith [pow_nonneg (norm_nonneg w) 4], ?_⟩
  rw [(hasDerivAt_gauss w).deriv, norm_mul, norm_neg, norm_mul, Complex.norm_two]
  nlinarith [norm_nonneg w]

/-- The leaf y e^{−y²}, y = √z θ/(2t): TameH of order 1/2 on the disc. -/
theorem tameH_xgauss_leaf {l R : ℝ} (hR : 0 < R) (hRl : R < l) :
    TameH (ball (l : ℂ) R) (1 / 2)
      (fun z q => sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ) *
        Complex.exp (-(sqrtC z * ((q.2 / (2 * exp (-q.1 / 2)) : ℝ) : ℂ)) ^ 2)) := by
  have ha : 0 < (l - R) / (l + R) := div_pos (by linarith) (by linarith)
  refine tameH_sqrt_leaf hR hRl (H := fun w => w * Complex.exp (-w ^ 2))
    (MH := 1 + 2 / ((l - R) / (l + R)) ^ 2)
    (MH' := 3 * (1 + 2 / ((l - R) / (l + R)) ^ 2)) (fun w => (hasDerivAt_xgauss w).differentiableAt)
    fun w hw => ?_
  have hb := gauss_sector_le ha w hw
  have hx : ‖w‖ ≤ 1 + ‖w‖ ^ 4 := by
    nlinarith [sq_nonneg (‖w‖ ^ 2 - 1 / 2), sq_nonneg (‖w‖ - 1 / 2)]
  have hx2 : 1 + 2 * ‖w‖ ^ 2 ≤ 3 * (1 + ‖w‖ ^ 4) := by nlinarith [sq_nonneg (‖w‖ ^ 2 - 1)]
  have hn := norm_nonneg (Complex.exp (-w ^ 2))
  refine ⟨?_, ?_⟩
  · rw [norm_mul]; nlinarith [pow_nonneg (norm_nonneg w) 4]
  · rw [(hasDerivAt_xgauss w).deriv, norm_mul]
    have h1 : ‖(1 : ℂ) - 2 * w ^ 2‖ ≤ 1 + 2 * ‖w‖ ^ 2 := by
      calc ‖(1 : ℂ) - 2 * w ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖2 * w ^ 2‖ := norm_sub_le _ _
        _ = 1 + 2 * ‖w‖ ^ 2 := by rw [norm_one, norm_mul, norm_pow, Complex.norm_two]
    calc ‖(1 : ℂ) - 2 * w ^ 2‖ * ‖Complex.exp (-w ^ 2)‖
        ≤ (1 + 2 * ‖w‖ ^ 2) * ‖Complex.exp (-w ^ 2)‖ := mul_le_mul_of_nonneg_right h1 hn
      _ ≤ 3 * (1 + ‖w‖ ^ 4) * ‖Complex.exp (-w ^ 2)‖ := mul_le_mul_of_nonneg_right hx2 hn
      _ ≤ 3 * (1 + 2 / ((l - R) / (l + R)) ^ 2) := by rw [mul_assoc]; linarith

end Karman.BaseC

#print axioms Karman.BaseC.interiorC_eq
#print axioms Karman.BaseC.interior_holo
#print axioms Karman.BaseC.hasDerivAt_erfC
#print axioms Karman.BaseC.norm_deriv_erfC_le
#print axioms Karman.BaseC.differentiableOn_erfC_sqrtC_mul
#print axioms Karman.BaseC.TameH.mul
#print axioms Karman.BaseC.tameH_interior
#print axioms Karman.BaseC.TameH.comp_sector
#print axioms Karman.BaseC.tameH_erfC_leaf
#print axioms Karman.BaseC.tameH_sqrt_leaf
#print axioms Karman.BaseC.tameH_gauss_leaf
#print axioms Karman.BaseC.tameH_xgauss_leaf
