import Karman.KernelClause
import Karman.MassStep

/-! # `highForm` as the pencil form on jetV ∘ reflectJet (`notes/lean/high-form-spec.md`)

For v with `Z v` (no equation), u with `Derivatives u`, `Solenoidal u` and `SteadyCmp (correction l u) φ`,
w = `jetV κ (reflectJet v)` and the pencil P = 𝒦 + z'𝒩 + l(𝒯(e₁ + C_l) + 𝒯(correction l u)):

* `inner_interior_resid`: for every interior trial field ψ, ⟪ψ, P w⟫ = ∫ Σₖ conj ψₖ · Rₖ, with
  R = `resid` = −Δṽ + z'ṽ + l Σᵢ(b̃ᵢ ∂ᵢṽ + ṽᵢ ∂ᵢb̃) (ṽ = reflectJet v, b̃ = `btil l φ`): the A4 computation of
  KernelWeak.lean without the equation (weak identities E1, E2, E3 only);
* `inner_jetV_of_tests`: an identity ⟪ψ, A w⟫ = ∫ ψ̄·R on test fields, R ∈ L², passes to ⟪w, A w⟫ = ∫ w̄·R;
* `resid_ae`: R(x) = z'ṽ(x) − (lin l u v)(−x) a.e.;
* `pair_resid`: ∫ ṽ̄·R = z'·massDiag v − formDiag l u v (change of variables x ↦ −x), and lin l u v ∈ L²;
* `pencil_form_eq`, `highForm_eq_pencil`, `highForm_eq_ukz`, `formDiag_integrable`, `rotated_embed`.
-/

noncomputable section
namespace Karman.Wake
namespace HF
open MeasureTheory Filter Set VK Freq KW
open scoped Topology ComplexConjugate NNReal

/-! ## The pairing ∫ f̄·g -/

/-- ∫ f̄·g, in the form of `formDiag`. -/
def pairF (f g : Field ℂ) : ℂ := ∫ x, star (f x 0) * g x 0 + star (f x 1) * g x 1 ∂dx

lemma integrable_pair {f g : Field ℂ} (hf : MemLp f 2 dx) (hg : MemLp g 2 dx) :
    Integrable (fun x => star (f x 0) * g x 0 + star (f x 1) * g x 1) dx :=
  ((hf.eval 0).star.integrable_mul (hg.eval 0)).add ((hf.eval 1).star.integrable_mul (hg.eval 1))

lemma pairF_sub {f f' g : Field ℂ} (hf : MemLp f 2 dx) (hf' : MemLp f' 2 dx) (hg : MemLp g 2 dx) :
    pairF f g - pairF f' g = pairF (f - f') g := by
  unfold pairF
  rw [← integral_sub (integrable_pair hf hg) (integrable_pair hf' hg)]
  congr 1; funext x
  simp only [Pi.sub_apply, star_sub]
  ring

/-- Cauchy–Schwarz for the pairing (the argument of `LimitPressure.pressure_pair_bound`, which is private). -/
lemma pair_bound {f g : Field ℂ} (hf : MemLp f 2 dx) (hg : MemLp g 2 dx) :
    ‖pairF f g‖ ≤ lpNorm f 2 dx * (lpNorm g 2 dx + lpNorm g 2 dx) := by
  have hi : Integrable (fun x => ‖f x‖ * ‖g x‖) dx := hf.norm.integrable_mul hg.norm
  have hc : (∫ x, ‖f x‖ * ‖g x‖ ∂dx) ≤ lpNorm f 2 dx * lpNorm g 2 dx := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf.1,
        lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hg.1]
    simpa only [ENNReal.toReal_ofNat, one_div] using
      integral_mul_norm_le_Lp_mul_Lq (f := f) (g := g) (μ := dx) Real.HolderConjugate.two_two
        (by simpa only [ENNReal.ofReal_ofNat] using hf)
        (by simpa only [ENNReal.ofReal_ofNat] using hg)
  rw [mul_add]
  refine (norm_integral_le_of_norm_le (hi.fun_add hi) ?_).trans ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    have h (i : Idx) : ‖star (f x i) * g x i‖ ≤ ‖f x‖ * ‖g x‖ := by
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ i) (norm_nonneg _) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add (h 0) (h 1))
  · rw [integral_add hi hi]
    exact add_le_add hc hc

lemma sum_conj_eq_pair (f R : Field ℂ) :
    (∫ x, ∑ k : Idx, conj (f x k) * R x k ∂dx) = pairF f R := by
  unfold pairF
  simp only [Fin.sum_univ_two, starRingEnd_apply]

private lemma star_mul_self_mass (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma massDiag_eq_pair (v : Jet ℂ) : (massDiag v : ℂ) = pairF v.u v.u := by
  rw [massDiag, ← integral_complex_ofReal, pairF]
  congr 1; funext x
  simp only [Complex.ofReal_add, star_mul_self_mass]

/-! ## The residual field and its pointwise algebra -/

/-- R = −Δw + z w + l Σᵢ(bᵢ ∂ᵢw + wᵢ ∂ᵢb). -/
def resid (l : ℝ) (z : ℂ) (b : Point → Idx → ℝ) (w : Jet ℂ) : Field ℂ := fun x k =>
  -(w.dd 0 0 x k + w.dd 1 1 x k) + z * w.u x k +
    (l : ℂ) * ∑ i : Idx, (((b x i : ℝ) : ℂ) * w.d i x k + w.u x i * ((partialD i b x k : ℝ) : ℂ))

/-- The algebra of the interior pairing at one point, without the equation (atoms as in
`KW.pencil_algebra`). -/
lemma resid_algebra (l z : ℂ) (P : Idx → ℂ) (Q : Idx → Idx → ℂ) (b : Idx → ℂ) (D : Idx → Idx → ℂ)
    (W : Idx → ℂ) (Wd : Idx → Idx → ℂ) (Wdd : Idx → Idx → Idx → ℂ)
    (hD : D 0 0 + D 1 1 = 0) (hW : Wd 0 0 + Wd 1 1 = 0) :
    (∑ i : Idx, ∑ k : Idx, Q i k * Wd i k) + z * (∑ k : Idx, P k * W k) -
        l * (∑ i : Idx, ∑ k : Idx, Q i k * (b i * W k + W i * b k)) -
      ((∑ i : Idx, ∑ k : Idx, (Q i k * Wd i k + P k * Wdd i i k)) -
        l * (∑ i : Idx, ∑ k : Idx, (((Q i k * b i + P k * D i i) * W k + P k * b i * Wd i k) +
          ((Q i k * b k + P k * D i k) * W i + P k * b k * Wd i i)))) =
      ∑ k : Idx, P k * (-(Wdd 0 0 k + Wdd 1 1 k) + z * W k +
        l * ∑ i : Idx, (b i * Wd i k + W i * D i k)) := by
  simp only [Fin.sum_univ_two]
  linear_combination (l * (P 0 * W 0 + P 1 * W 1)) * hD + (l * (P 0 * b 0 + P 1 * b 1)) * hW

/-! ## Step 1: interior trial fields -/

/-- **The pencil paired with an interior trial field**, for any v with `Z v` (no equation). -/
theorem inner_interior_resid (κ : ℝ) [Fact (0 < κ)] {l : ℝ} {u : Jet ℝ} {z : ℂ} {v : Jet ℂ}
    {φ : Point → Idx → ℝ} (hZ : Z v) (hu : Derivatives u) (hsol : Solenoidal u)
    (hs : SteadyCmp (correction l u) φ) (ψ : TestSol κ) (hψ : tsupport ψ.val ⊆ Ω) :
    inner ℂ (toVκ κ ψ) ((gradOp κ + z • massOp κ + (l : ℂ) • (baseTransportK κ l + transOpOfK κ (correction l u)))
      (jetV κ (reflectJet v))) =
      ∫ x, ∑ k : Idx, conj (ψ.val x k) * resid l z (btil l φ) (reflectJet v) x k ∂dx := by
  set w := reflectJet v with hwdef
  have hw : H1Approx w := h1Approx_reflectJet (ZDens.h1Approx_of_Z hZ)
  obtain ⟨hbm, ⟨Bt, hBt⟩, ⟨Lb, hLb⟩, -⟩ := btil_props hs
  set bt := btil l φ with hbtdef
  set F := ψ.val with hFdef
  have hF : LipSol F := ψ.lip
  have hdw := derivs_reflectJet hZ.1
  rw [transport_eq κ hs hbm hBt, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right]
  obtain ⟨ig, eg⟩ := pair_grad κ hw ψ
  obtain ⟨im, em⟩ := pair_mass κ hw ψ
  obtain ⟨it, et⟩ := pair_trans κ hw ψ bt hbm Bt hBt
  rw [eg, em, et]
  set g := fun x => ∑ i : Idx, ∑ k : Idx, conj (partialD i F x k) * w.d i x k with hgdef
  set m := fun x => ∑ k : Idx, conj (F x k) * w.u x k with hmdef
  set t := fun x => ∑ i : Idx, ∑ k : Idx, conj (partialD i F x k) * ((bt x i : ℂ) * w.u x k + w.u x i * (bt x k : ℂ))
    with htdef
  have hgm : Integrable (fun x => g x + z * m x) dx := ig.add (im.const_mul z)
  have hint : Integrable (fun x => g x + z * m x - (l : ℂ) * t x) dx := hgm.sub (it.const_mul _)
  have hsplit : (∫ x, g x ∂dx) + z * (∫ x, m x ∂dx) + (l : ℂ) * -(∫ x, t x ∂dx) =
      ∫ x, (g x + z * m x - (l : ℂ) * t x) ∂dx := by
    rw [integral_sub hgm (it.const_mul _), integral_add ig (im.const_mul z),
      integral_const_mul, integral_const_mul]
    ring
  rw [hsplit]
  have hE1 : ∀ i k, Integrable (E1 F w i k) dx ∧ ∫ x, E1 F w i k x ∂dx = 0 := fun i k => by
    obtain ⟨⟨C, hC⟩, hc, hts⟩ := cψ_test hF hψ k
    exact weak_zero (hdw.2 i i k) hC hc hts
  have hE2 : ∀ i k, Integrable (E2 F bt w i k) dx ∧ ∫ x, E2 F bt w i k x ∂dx = 0 := fun i k => by
    obtain ⟨⟨C, hC⟩, hc, hts⟩ := cψb_test hF hψ hLb hBt k i
    exact weak_zero (hdw.1 i k) hC hc hts
  have hE3 : ∀ i k, Integrable (E3 F bt w i k) dx ∧ ∫ x, E3 F bt w i k x ∂dx = 0 := fun i k => by
    obtain ⟨⟨C, hC⟩, hc, hts⟩ := cψb_test hF hψ hLb hBt k k
    exact weak_zero (hdw.1 i i) hC hc hts
  have hS := z0_sub (z0_sum fun i => z0_sum fun k => hE1 i k)
    (z0_mul (l : ℂ) (z0_sum fun i => z0_sum fun k => z0_add (hE2 i k) (hE3 i k)))
  have hdiff := integral_sub hint hS.1
  rw [hS.2, sub_zero] at hdiff
  rw [← hdiff]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hF.ae_diff, ae_restrict_of_ae (hLb.ae_differentiableAt (μ := volume)),
    btil_div hu hsol hs, div_zero_of_h1Approx hw] with x hdF hdb hdivb hdivw
  have hD : ((partialD 0 bt x 0 : ℝ) : ℂ) + ((partialD 1 bt x 1 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_add, hdivb, Complex.ofReal_zero]
  have key := resid_algebra (l : ℂ) z (fun k => conj (F x k)) (fun i k => conj (partialD i F x k))
    (fun i => ((bt x i : ℝ) : ℂ)) (fun i k => ((partialD i bt x k : ℝ) : ℂ)) (fun k => w.u x k)
    (fun i k => w.d i x k) (fun i j k => w.dd i j x k) hD hdivw
  simp only [Fin.sum_univ_two] at key
  simp only [hgdef, hmdef, htdef, E1, E2, E3, resid, Fin.sum_univ_two, pd_cψ hdF, pd_cψb hdF hdb]
  simp only [cψ, cψb]
  linear_combination key

/-! ## Step 2: from test fields to w itself -/

/-- An identity ⟪ψ, A w⟫ = ∫ ψ̄·R on test fields, with R ∈ L², holds for w = jetV κ v itself. -/
theorem inner_jetV_of_tests (κ : ℝ) [Fact (0 < κ)] {w : Jet ℂ} (hw : H1Approx w) (A : Vκ κ →L[ℂ] Vκ κ)
    {R : Field ℂ} (hR : MemLp R 2 dx)
    (h : ∀ f : Field ℂ, ∀ hf : Test f,
      inner ℂ (toVκ κ (TestSol.mk κ f (lipSol_of_test hf))) (A (jetV κ w)) = pairF f R) :
    inner ℂ (jetV κ w) (A (jetV κ w)) = pairF w.u R := by
  obtain ⟨f, hf, hd, hu⟩ := exists_approx_seq hw
  have h1 := (tendsto_jetV κ hw hf hd hu).inner (tendsto_const_nhds (x := A (jetV κ w))) (𝕜 := ℂ)
  have h1' : Tendsto (fun n => pairF (f n) R) atTop (𝓝 (inner ℂ (jetV κ w) (A (jetV κ w)))) :=
    h1.congr fun n => h (f n) (hf n)
  have h2 : Tendsto (fun n => pairF (f n) R) atTop (𝓝 (pairF w.u R)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun n => lpNorm (w.u - f n) 2 dx * (lpNorm R 2 dx + lpNorm R 2 dx)) atTop (𝓝 0) := by
      simpa using hu.mul_const (lpNorm R 2 dx + lpNorm R 2 dx)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
    rw [norm_sub_rev, pairF_sub hw.1 (memLp_test (hf n)) hR]
    exact pair_bound (hw.1.sub (memLp_test (hf n))) hR
  exact tendsto_nhds_unique h1' h2

/-! ## Step 3: the residual is in L², and the change of variables -/

lemma memLp_bdd_mul {c g : Point → ℂ} (hc : AEStronglyMeasurable c dx) {C : ℝ} (hC : ∀ x, ‖c x‖ ≤ C)
    (hg : MemLp g 2 dx) : MemLp (fun x => c x * g x) 2 dx :=
  hg.of_le_mul (hc.mul hg.1) (ae_of_all _ fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

lemma memLp_mul_bdd {c g : Point → ℂ} (hc : AEStronglyMeasurable c dx) {C : ℝ} (hC : ∀ x, ‖c x‖ ≤ C)
    (hg : MemLp g 2 dx) : MemLp (fun x => g x * c x) 2 dx := by
  simpa only [mul_comm] using memLp_bdd_mul hc hC hg

/-- **The residual is in L²**: ṽ.dd, ṽ.d, ṽ ∈ L² (from `Z v`), b̃ and ∂b̃ bounded. -/
theorem memLp_resid {l : ℝ} {u : Jet ℝ} {z : ℂ} {v : Jet ℂ} {φ : Point → Idx → ℝ} (hZ : Z v)
    (hs : SteadyCmp (correction l u) φ) : MemLp (resid l z (btil l φ) (reflectJet v)) 2 dx := by
  obtain ⟨hbm, ⟨Bt, hBt⟩, ⟨Lb, hLb⟩, -⟩ := btil_props hs
  set w := reflectJet v with hwdef
  have hdd : ∀ i j k, MemLp (fun x => w.dd i j x k) 2 dx := fun i j k =>
    ((hZ.2.2.2.1 i j).eval k).comp_measurePreserving WeakPartials.mp_neg_dx
  have hd : ∀ i k, MemLp (fun x => w.d i x k) 2 dx := fun i k =>
    (((hZ.2.2.1 i).eval k).comp_measurePreserving WeakPartials.mp_neg_dx).neg
  have hu0 : ∀ k, MemLp (fun x => w.u x k) 2 dx := fun k =>
    (hZ.2.1.eval k).comp_measurePreserving WeakPartials.mp_neg_dx
  have hb0 : ∀ i k, MemLp (fun x => ((btil l φ x i : ℝ) : ℂ) * w.d i x k) 2 dx := fun i k =>
    memLp_bdd_mul (Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp hbm)).aestronglyMeasurable
      (C := Bt) (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hBt x i) (hd i k)
  have hb1 : ∀ i k, MemLp (fun x => w.u x i * ((partialD i (btil l φ) x k : ℝ) : ℂ)) 2 dx := fun i k =>
    memLp_mul_bdd (Complex.measurable_ofReal.comp
        ((measurable_pi_apply k).comp (measurable_pd (btil l φ) i))).aestronglyMeasurable
      (C := Lb) (fun x => by
        rw [Complex.norm_real]
        exact (norm_le_pi_norm (partialD i (btil l φ) x) k).trans (norm_pd_le hLb i x)) (hu0 i)
  refine memLp_pi_iff.2 fun k => ?_
  simp only [resid, Fin.sum_univ_two]
  exact ((((hdd 0 0 k).add (hdd 1 1 k)).neg).add ((hu0 k).const_mul z)).add
    ((((hb0 0 k).add (hb1 0 k)).add ((hb0 1 k).add (hb1 1 k))).const_mul (l : ℂ))

/-- **The reflection identity**: R(x) = z ṽ(x) − (lin l u v)(−x) for dx-a.e. x. -/
theorem resid_ae {l : ℝ} {u : Jet ℝ} {z : ℂ} {v : Jet ℂ} {φ : Point → Idx → ℝ} (hu : Derivatives u)
    (hs : SteadyCmp (correction l u) φ) :
    ∀ᵐ x ∂dx, ∀ k, resid l z (btil l φ) (reflectJet v) x k = z * v.u (-x) k - lin l u v (-x) k := by
  obtain ⟨-, -, -, hrep⟩ := btil_props hs
  have hpart : ∀ᵐ x ∂dx, ∀ i k, partialD i (btil l φ) x k = u.d i (-x) k := by
    have h00 := btil_partial hu hs 0 0
    have h01 := btil_partial hu hs 0 1
    have h10 := btil_partial hu hs 1 0
    have h11 := btil_partial hu hs 1 1
    filter_upwards [h00, h01, h10, h11] with x a b c d
    intro i k
    fin_cases i <;> fin_cases k
    · exact a
    · exact b
    · exact c
    · exact d
  filter_upwards [hrep, hpart] with x hrx hpx k
  have r0 : ((btil l φ x 0 : ℝ) : ℂ) = 1 - ((u.u (-x) 0 : ℝ) : ℂ) := by
    rw [hrx 0]; simp [e₁]
  have r1 : ((btil l φ x 1 : ℝ) : ℂ) = -((u.u (-x) 1 : ℝ) : ℂ) := by
    rw [hrx 1]; simp [e₁]
  -- lin's casts are `RCLike.ofReal`, equal to `Complex.ofReal` by `rfl`
  have hlin : lin l u v (-x) k = (v.dd 0 0 (-x) k + v.dd 1 1 (-x) k) + (l : ℂ) * (v.d 0 (-x) k -
      (((u.u (-x) 0 : ℝ) : ℂ) * v.d 0 (-x) k + ((u.u (-x) 1 : ℝ) : ℂ) * v.d 1 (-x) k) -
      (v.u (-x) 0 * ((u.d 0 (-x) k : ℝ) : ℂ) + v.u (-x) 1 * ((u.d 1 (-x) k : ℝ) : ℂ))) := rfl
  rw [hlin]
  simp only [resid, reflectJet, Fin.sum_univ_two, r0, r1, hpx 0 k, hpx 1 k]
  ring

/-- **∫ ṽ̄·R = z·massDiag v − formDiag l u v**, and lin l u v ∈ L². -/
theorem pair_resid {l : ℝ} {u : Jet ℝ} {z : ℂ} {v : Jet ℂ} {φ : Point → Idx → ℝ} (hZ : Z v)
    (hu : Derivatives u) (hs : SteadyCmp (correction l u) φ) :
    MemLp (lin l u v) 2 dx ∧
      pairF (reflectJet v).u (resid l z (btil l φ) (reflectJet v)) = z * (massDiag v : ℂ) - formDiag l u v := by
  have hv : MemLp v.u 2 dx := hZ.2.1
  have hvn : MemLp (fun x => v.u (-x)) 2 dx := hv.comp_measurePreserving WeakPartials.mp_neg_dx
  have hR := memLp_resid (z := z) hZ hs
  have hae := resid_ae (z := z) (v := v) hu hs
  have hLn : MemLp (fun x => lin l u v (-x)) 2 dx := by
    refine ((hvn.const_smul z).sub hR).ae_eq ?_
    filter_upwards [hae] with x hx
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx k]
    ring
  have hL : MemLp (lin l u v) 2 dx := by
    have h := hLn.comp_measurePreserving WeakPartials.mp_neg_dx
    simpa only [Function.comp_def, neg_neg] using h
  refine ⟨hL, ?_⟩
  set G : Field ℂ := z • v.u - lin l u v with hGdef
  have e1 : pairF (reflectJet v).u (resid l z (btil l φ) (reflectJet v)) =
      pairF (fun x => v.u (-x)) (fun x => G (-x)) := by
    unfold pairF
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx 0, hx 1, hGdef]; rfl
  have e2 : pairF (fun x => v.u (-x)) (fun x => G (-x)) = pairF v.u G :=
    WeakPartials.mp_neg_dx.integral_comp WeakPartials.memb_neg
      (fun y => star (v.u y 0) * G y 0 + star (v.u y 1) * G y 1)
  have hm := integrable_pair hv hv
  have hl' := integrable_pair hv hL
  have e3 : pairF v.u G = z * pairF v.u v.u - formDiag l u v := by
    unfold pairF formDiag
    rw [← integral_const_mul, ← integral_sub (hm.const_mul z) hl']
    congr 1; funext x
    simp only [hGdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1, e2, e3, massDiag_eq_pair]

end HF

open MeasureTheory Filter Set VK Freq KW HF
open scoped ComplexConjugate

/-- **⟪w, P w⟫ = z'·massDiag v − formDiag l u v** for w = jetV κ (reflectJet v), on all of Z. -/
theorem inner_pencil_self (κ : ℝ) [Fact (0 < κ)] {l : ℝ} {u : Jet ℝ} {v : Jet ℂ}
    {φ : Point → Idx → ℝ} (hv : Z v) (hu : Derivatives u) (hsol : Solenoidal u)
    (hs : SteadyCmp (correction l u) φ) (z' : ℂ) :
    inner ℂ (jetV κ (reflectJet v)) ((gradOp κ + z' • massOp κ +
        (l : ℂ) • (baseTransportK κ l + transOpOfK κ (correction l u))) (jetV κ (reflectJet v))) =
      z' * (massDiag v : ℂ) - formDiag l u v := by
  have hw := h1Approx_reflectJet (ZDens.h1Approx_of_Z hv)
  rw [inner_jetV_of_tests κ hw _ (memLp_resid (z := z') hv hs) fun f hf => by
    rw [inner_interior_resid κ hv hu hsol hs (TestSol.mk κ f (lipSol_of_test hf)) hf.2.2.1]
    exact sum_conj_eq_pair f _]
  exact (pair_resid hv hu hs).2

/-- **highForm's inner quantity is the pencil form** on jetV κ ∘ reflectJet, on all of Z (the hypothesis
`l ≠ 0` of the specification is not needed). -/
theorem pencil_form_eq (κ : ℝ) [Fact (0 < κ)] {l : ℝ} (_hl : l ≠ 0) {u : Jet ℝ} {z : ℂ} {v : Jet ℂ}
    {φ : Point → Idx → ℝ} (hv : Z v) (hu : Derivatives u) (hsol : Solenoidal u)
    (hs : SteadyCmp (correction l u) φ) (k : ℕ) :
    ((LC / l : ℝ) : ℂ) * ((k : ℂ) * z * (massDiag v : ℂ) - formDiag l u v) =
      inner ℂ (jetV κ (reflectJet v)) ((((LC / l : ℝ) : ℂ)) • (gradOp κ + ((k : ℂ) * z) • massOp κ +
        (l : ℂ) • (baseTransportK κ l + transOpOfK κ (correction l u))) (jetV κ (reflectJet v))) := by
  rw [inner_smul_right, inner_pencil_self κ hv hu hsol hs ((k : ℂ) * z)]

/-- **highForm as the rotated pencil form.** -/
theorem highForm_eq_pencil (κ : ℝ) [Fact (0 < κ)] {l : ℝ} (hl : l ≠ 0) {u : Jet ℝ} {z : ℂ} {v : Jet ℂ}
    {φ : Point → Idx → ℝ} (hv : Z v) (hu : Derivatives u) (hsol : Solenoidal u)
    (hs : SteadyCmp (correction l u) φ) (δ : ℝ) (k : ℕ) :
    highForm l u z δ k v = ((1 - (δ : ℂ) * Complex.I) * inner ℂ (jetV κ (reflectJet v))
      ((((LC / l : ℝ) : ℂ)) • (gradOp κ + ((k : ℂ) * z) • massOp κ +
        (l : ℂ) • (baseTransportK κ l + transOpOfK κ (correction l u))) (jetV κ (reflectJet v)))).re := by
  rw [highForm, mul_assoc, pencil_form_eq κ hl hv hu hsol hs k]

/-- **highForm as the rotated form of the frequency-k operator `UKz`** (k = 12 for `rotated`). -/
theorem highForm_eq_ukz (zf : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) {l : ℝ} (hl : l ≠ 0) {u : Jet ℝ}
    {v : Jet ℂ} {φ : Point → Idx → ℝ} (hgs : gs l = correction l u) (hv : Z v) (hu : Derivatives u)
    (hsol : Solenoidal u) (hs : SteadyCmp (correction l u) φ) (δ : ℝ) (k : ℕ) :
    highForm l u (zf l) δ k v = ((1 - (δ : ℂ) * Complex.I) *
      inner ℂ (jetV (kapK k) (reflectJet v)) (UKz zf gs k l (jetV (kapK k) (reflectJet v)))).re := by
  rw [highForm_eq_pencil (kapK k) hl hv hu hsol hs δ k, ukz_eq_smul zf gs k hl, hgs]

/-- **formDiag's integrand is integrable** (and lin l u v ∈ L²) on all of Z. -/
theorem formDiag_integrable {l : ℝ} {u : Jet ℝ} {v : Jet ℂ} {φ : Point → Idx → ℝ} (hv : Z v)
    (hu : Derivatives u) (hs : SteadyCmp (correction l u) φ) :
    MemLp (lin l u v) 2 dx ∧
      Integrable (fun x => star (v.u x 0) * lin l u v x 0 + star (v.u x 1) * lin l u v x 1) dx := by
  have hL := (pair_resid (z := 0) hv hu hs).1
  exact ⟨hL, integrable_pair hv.2.1 hL⟩

/-- **The embedding clause of `rotated`** for V = jetV κ ∘ reflectJet. -/
theorem rotated_embed (κ : ℝ) [Fact (0 < κ)] :
    ∃ C : ℝ, ∀ v : Jet ℂ, Z v → lpNorm v.u 2 dx ≤ C * ‖jetV κ (reflectJet v)‖ := by
  refine ⟨1 / Real.sqrt κ, fun v hv => ?_⟩
  have h1 := lpNorm_le_jetV κ (h1Approx_reflectJet (ZDens.h1Approx_of_Z hv))
  have h2 : lpNorm (reflectJet v).u 2 dx = lpNorm v.u 2 dx := lpNorm_comp_neg hv.2.1.1 2
  rw [h2] at h1
  rw [one_div_mul_eq_div]
  exact h1

end Karman.Wake

#print axioms Karman.Wake.HF.inner_interior_resid
#print axioms Karman.Wake.inner_pencil_self
#print axioms Karman.Wake.pencil_form_eq
#print axioms Karman.Wake.highForm_eq_pencil
#print axioms Karman.Wake.highForm_eq_ukz
#print axioms Karman.Wake.formDiag_integrable
#print axioms Karman.Wake.rotated_embed
