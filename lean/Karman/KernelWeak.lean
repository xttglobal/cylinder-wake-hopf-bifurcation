import Karman.KernelWeak2
import Karman.FreqPencil

/-! # The weak identity of the shifted equation on V_κ for interior trial fields (A4 of
`notes/lean/kernel-weak-spec.md`)

`pencil_inner_interior`: for v with `Shifted l u z v 0`, every κ > 0 and every trial field ψ with
tsupport ψ ⊆ Ω,

  ⟪ψ, (𝒦 + z𝒩 + l(𝒯(e₁ + C_l) + 𝒯(correction l u))) jetV κ (reflectJet v)⟫ = 0.

Premises beyond the shifted equation: `Derivatives u`, `Solenoidal u` and `SteadyCmp (correction l u) φ`; the
base-flow facts enter through `centreField_props` with the proved knot data.

Proof. With w = reflectJet v and b̃ = `btil l φ` (A3), the transport sum is 𝒯(b̃) (a.e. equal fields), and the
pairing is ∫ g + z ∫ m − l ∫ t with
  g = Σᵢₖ conj(∂ᵢψₖ) ∂ᵢwₖ,  m = Σₖ conj(ψₖ) wₖ,  t = Σᵢₖ conj(∂ᵢψₖ)(b̃ᵢwₖ + wᵢb̃ₖ).
Pointwise a.e. (`pencil_algebra`), g + z m − l t equals
  Σᵢₖ E1ᵢₖ − l Σᵢₖ (E2ᵢₖ + E3ᵢₖ) + Σₖ E4ₖ,
where each E is the integrand ∂ᵢΨ·f + Ψ·g of a weak identity against a Lipschitz test Ψ with compact support
in Ω (A1, `weak_zero`), hence integrable with integral 0:
  E1: Ψ = conj ψₖ against ∂ᵢwₖ → ∂ᵢ∂ᵢwₖ;      E2: Ψ = conj ψₖ · b̃ᵢ against wₖ → ∂ᵢwₖ;
  E3: Ψ = conj ψₖ · b̃ₖ against wᵢ → ∂ᵢwᵢ;     E4: Ψ = conj ψₖ against p(−x) → −(∂ₖp)(−x).
The identity uses the equation at −x (Δwₖ − l Σᵢ(b̃ᵢ∂ᵢwₖ + wᵢ∂ᵢb̃ₖ) − z wₖ = (∂ₖp)(−x)), the a.e. product rule,
div b̃ = 0, div w = 0 and div ψ = 0.
-/

noncomputable section
namespace Karman.Wake
namespace KW
open MeasureTheory Filter Set VK Freq
open scoped Topology ContDiff ComplexConjugate NNReal

/-! ## Lipschitz tests built from a trial field -/

/-- conj ψₖ. -/
def cψ (F : Field ℂ) (k : Idx) : Point → ℂ := fun y => conj (F y k)

/-- conj ψₖ · bⱼ. -/
def cψb (F : Field ℂ) (b : Point → Idx → ℝ) (k j : Idx) : Point → ℂ := fun y => conj (F y k) * ((b y j : ℝ) : ℂ)

lemma lip_mul_bdd {f g : Point → ℂ} {Kf Kg Mf Mg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ x, ‖f x‖ ≤ Mf) (hgb : ∀ x, ‖g x‖ ≤ Mg) :
    LipschitzWith (Mf * Kg + Mg * Kf) (fun x => f x * g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm]
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  have h1 : ‖g x - g y‖ ≤ Kg * dist x y := by rw [← dist_eq_norm]; exact hg.dist_le_mul x y
  have h2 : ‖f x - f y‖ ≤ Kf * dist x y := by rw [← dist_eq_norm]; exact hf.dist_le_mul x y
  rw [e]
  calc ‖f x * (g x - g y) + g y * (f x - f y)‖ ≤ ‖f x‖ * ‖g x - g y‖ + ‖g y‖ * ‖f x - f y‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ Mf * (Kg * dist x y) + Mg * (Kf * dist x y) :=
        add_le_add (mul_le_mul (hfb x) h1 (norm_nonneg _) Mf.2) (mul_le_mul (hgb y) h2 (norm_nonneg _) Mg.2)
    _ = ((Mf * Kg + Mg * Kf : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

lemma cψ_lip {F : Field ℂ} {C : ℝ≥0} (hF : LipschitzWith C F) (k : Idx) : LipschitzWith C (cψ F k) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [cψ]
    rw [Complex.dist_conj_conj]
    exact (dist_le_pi_dist (F x) (F y) k).trans (hF.dist_le_mul x y)

lemma ofb_lip {b : Point → Idx → ℝ} {L : ℝ≥0} (hb : LipschitzWith L b) (j : Idx) :
    LipschitzWith L (fun y => ((b y j : ℝ) : ℂ)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact (dist_le_pi_dist (b x) (b y) j).trans (hb.dist_le_mul x y)

/-- Support, compact support and Lipschitz bound of the tests, for a trial field ψ with tsupport in Ω. -/
lemma cψ_test {F : Field ℂ} (hF : LipSol F) (hΩ : tsupport F ⊆ Ω) (k : Idx) :
    (∃ C : ℝ≥0, LipschitzWith C (cψ F k)) ∧ HasCompactSupport (cψ F k) ∧ tsupport (cψ F k) ⊆ Ω := by
  obtain ⟨C, hC⟩ := hF.1
  have hs : Function.support (cψ F k) ⊆ Function.support F := fun x hx h0 => hx (by simp [cψ, h0])
  exact ⟨⟨C, cψ_lip hC k⟩, hF.2.1.mono' (hs.trans (subset_tsupport F)), (closure_mono hs).trans hΩ⟩

lemma cψb_test {F : Field ℂ} (hF : LipSol F) (hΩ : tsupport F ⊆ Ω) {b : Point → Idx → ℝ} {L : ℝ≥0}
    (hb : LipschitzWith L b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B) (k j : Idx) :
    (∃ C : ℝ≥0, LipschitzWith C (cψb F b k j)) ∧ HasCompactSupport (cψb F b k j) ∧
      tsupport (cψb F b k j) ⊆ Ω := by
  obtain ⟨C, hC⟩ := hF.1
  obtain ⟨M, hM⟩ := hF.bound
  have hs : Function.support (cψb F b k j) ⊆ Function.support F := fun x hx h0 => hx (by simp [cψb, h0])
  refine ⟨⟨_, lip_mul_bdd (cψ_lip hC k) (ofb_lip hb j) (Mf := M.toNNReal) (Mg := B.toNNReal)
    (fun x => ?_) (fun x => ?_)⟩, hF.2.1.mono' (hs.trans (subset_tsupport F)), (closure_mono hs).trans hΩ⟩
  · show ‖cψ F k x‖ ≤ _
    simp only [cψ, Complex.norm_conj]; exact (hM k x).trans (Real.le_coe_toNNReal M)
  · show ‖((b x j : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hB x j).trans (Real.le_coe_toNNReal B)

/-! ## Partials of the tests -/

lemma hasFDerivAt_cψ {F : Field ℂ} {x : Point} (hd : DifferentiableAt ℝ F x) (k : Idx) :
    HasFDerivAt (cψ F k) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℂ) k).comp (fderiv ℝ F x))) x :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℂ) k).hasFDerivAt.comp x hd.hasFDerivAt)

lemma hasFDerivAt_ofb {b : Point → Idx → ℝ} {x : Point} (hd : DifferentiableAt ℝ b x) (j : Idx) :
    HasFDerivAt (fun y => ((b y j : ℝ) : ℂ)) (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j).comp (fderiv ℝ b x))) x :=
  Complex.ofRealCLM.hasFDerivAt.comp x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j).hasFDerivAt.comp x hd.hasFDerivAt)

lemma pd_cψ {F : Field ℂ} {x : Point} (hd : DifferentiableAt ℝ F x) (i k : Idx) :
    partialD i (cψ F k) x = conj (partialD i F x k) := by
  unfold partialD
  rw [(hasFDerivAt_cψ hd k).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply]

lemma pd_cψb {F : Field ℂ} {b : Point → Idx → ℝ} {x : Point} (hd : DifferentiableAt ℝ F x)
    (hdb : DifferentiableAt ℝ b x) (i k j : Idx) :
    partialD i (cψb F b k j) x =
      conj (partialD i F x k) * ((b x j : ℝ) : ℂ) + conj (F x k) * ((partialD i b x j : ℝ) : ℂ) := by
  have e : cψb F b k j = fun y => cψ F k y * ((b y j : ℝ) : ℂ) := rfl
  unfold partialD
  have hm' : HasFDerivAt (fun y => cψ F k y * ((b y j : ℝ) : ℂ)) _ x :=
    (hasFDerivAt_cψ hd k).mul (hasFDerivAt_ofb hdb j)
  rw [e, hm'.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, cψ]
  ring

/-! ## Pairings of a trial field with the jet -/

lemma inner_L2_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A B : Lp E 2 dx)
    {g : Point → ℂ} (h : ∀ᵐ x ∂dx, inner ℂ (A x) (B x) = g x) :
    Integrable g dx ∧ inner ℂ A B = ∫ x, g x ∂dx :=
  ⟨(L2.integrable_inner A B).congr h, by rw [L2.inner_def]; exact integral_congr_ae h⟩

section Pair
variable (κ : ℝ) [Fact (0 < κ)] {w : Jet ℂ} (hw : H1Approx w) (ψ : TestSol κ)
include hw

lemma pair_grad :
    Integrable (fun x => ∑ i : Idx, ∑ k : Idx, conj (partialD i ψ.val x k) * w.d i x k) dx ∧
      inner ℂ (toVκ κ ψ) (gradOp κ (jetV κ w)) =
        ∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i ψ.val x k) * w.d i x k ∂dx := by
  rw [inner_gradOp, γ_toVκ, γ₀_apply]
  refine inner_L2_eq _ _ ?_
  filter_upwards [coeFn_γ₀ₗ κ ψ, coeFn_γ_jetV κ hw] with x h1 h2
  rw [h1, h2, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [gvec_apply, jgvec_apply, RCLike.inner_apply']

lemma pair_mass :
    Integrable (fun x => ∑ k : Idx, conj (ψ.val x k) * w.u x k) dx ∧
      inner ℂ (toVκ κ ψ) (massOp κ (jetV κ w)) = ∫ x, ∑ k : Idx, conj (ψ.val x k) * w.u x k ∂dx := by
  rw [inner_massOp, ι_toVκ, ι₀_apply]
  refine inner_L2_eq _ _ ?_
  filter_upwards [coeFn_ι₀ₗ κ ψ, coeFn_ι_jetV κ hw] with x h1 h2
  rw [h1, h2, PiLp.inner_apply]
  simp only [vec_apply, RCLike.inner_apply']

lemma pair_trans (b : Point → Idx → ℝ) (hb : Measurable b) (B : ℝ) (hB : ∀ x k, |b x k| ≤ B) :
    Integrable (fun x => ∑ i : Idx, ∑ k : Idx, conj (partialD i ψ.val x k) *
        ((b x i : ℂ) * w.u x k + w.u x i * (b x k : ℂ))) dx ∧
      inner ℂ (toVκ κ ψ) (transOp κ b hb B hB (jetV κ w)) =
        -∫ x, ∑ i : Idx, ∑ k : Idx, conj (partialD i ψ.val x k) *
          ((b x i : ℂ) * w.u x k + w.u x i * (b x k : ℂ)) ∂dx := by
  rw [inner_transOp, γ_toVκ, γ₀_apply]
  have h := inner_L2_eq (γ₀ₗ κ ψ) (β κ b hb B hB (jetV κ w)) (g := fun x => ∑ i : Idx, ∑ k : Idx,
    conj (partialD i ψ.val x k) * ((b x i : ℂ) * w.u x k + w.u x i * (b x k : ℂ))) (by
      filter_upwards [coeFn_γ₀ₗ κ ψ, coeFn_β_jetV κ b hb B hB hw] with x h1 h2
      rw [h1, h2, PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [gvec_apply, bvec_apply, RCLike.inner_apply'])
  exact ⟨h.1, by rw [h.2]⟩

end Pair

/-! ## The transport sum as one transport operator -/

lemma transport_eq (κ : ℝ) [Fact (0 < κ)] {l : ℝ} {u : Jet ℝ} {φ : Point → Idx → ℝ}
    (hs : SteadyCmp (correction l u) φ) (hbm : Measurable (btil l φ)) {Bt : ℝ}
    (hBt : ∀ x k, |btil l φ x k| ≤ Bt) :
    baseTransportK κ l + transOpOfK κ (correction l u) = transOp κ (btil l φ) hbm Bt hBt := by
  obtain ⟨Bg, hBg⟩ := hs.bdd_g
  have hsum : Measurable (transportField l + correction l u) := (measurable_transportField l).add hs.meas_g
  have hBs : ∀ x k, |(transportField l + correction l u) x k| ≤ (1 + baseBound l) + Bg := fun x k =>
    (abs_add_le _ _).trans (add_le_add (transportField_le l x k) (hBg x k))
  rw [transOpOfK_eq κ hs.meas_g hBg, baseTransportK,
    ← VK.transOp_add κ (measurable_transportField l) hs.meas_g (transportField_le l) hBg hsum hBs]
  refine VK.transOp_congr_ae κ _ _ _ _ ?_
  filter_upwards [ae_restrict_of_ae (baseField_ae_eq l), hs.ae] with x h1 h2
  funext k
  simp [Pi.add_apply, transportField, btil, centreField, h1, h2]

/-! ## The pointwise identity -/

/-- The algebra of the weak identity at one point (atoms: P = conj ψ, Q = conj ∂ψ, b = b̃, D = ∂b̃, W = w, Wd = ∂w,
Wdd = ∂∂w, q = p(−x), pg = (∂p)(−x)). -/
lemma pencil_algebra (l z : ℂ) (P : Idx → ℂ) (Q : Idx → Idx → ℂ) (b : Idx → ℂ) (D : Idx → Idx → ℂ)
    (W : Idx → ℂ) (Wd : Idx → Idx → ℂ) (Wdd : Idx → Idx → Idx → ℂ) (q : ℂ) (pg : Idx → ℂ)
    (heq : ∀ k, (Wdd 0 0 k + Wdd 1 1 k) - l * (b 0 * Wd 0 k + b 1 * Wd 1 k + (W 0 * D 0 k + W 1 * D 1 k)) -
      z * W k = pg k)
    (hD : D 0 0 + D 1 1 = 0) (hW : Wd 0 0 + Wd 1 1 = 0) (hQ : Q 0 0 + Q 1 1 = 0) :
    (∑ i : Idx, ∑ k : Idx, Q i k * Wd i k) + z * (∑ k : Idx, P k * W k) -
        l * (∑ i : Idx, ∑ k : Idx, Q i k * (b i * W k + W i * b k)) =
      (∑ i : Idx, ∑ k : Idx, (Q i k * Wd i k + P k * Wdd i i k)) -
        l * (∑ i : Idx, ∑ k : Idx, (((Q i k * b i + P k * D i i) * W k + P k * b i * Wd i k) +
          ((Q i k * b k + P k * D i k) * W i + P k * b k * Wd i i))) +
        ∑ k : Idx, (Q k k * q + P k * (-pg k)) := by
  have h0 := heq 0
  have h1 := heq 1
  simp only [Fin.sum_univ_two]
  linear_combination (-(P 0)) * h0 + (-(P 1)) * h1 + l * (P 0 * W 0 + P 1 * W 1) * hD +
    l * (P 0 * b 0 + P 1 * b 1) * hW - q * hQ

/-! ## Integrable with integral zero -/

lemma z0_add {f g : Point → ℂ} (hf : Integrable f dx ∧ ∫ x, f x ∂dx = 0) (hg : Integrable g dx ∧ ∫ x, g x ∂dx = 0) :
    Integrable (fun x => f x + g x) dx ∧ ∫ x, (f x + g x) ∂dx = 0 :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

lemma z0_sub {f g : Point → ℂ} (hf : Integrable f dx ∧ ∫ x, f x ∂dx = 0) (hg : Integrable g dx ∧ ∫ x, g x ∂dx = 0) :
    Integrable (fun x => f x - g x) dx ∧ ∫ x, (f x - g x) ∂dx = 0 :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2, sub_zero]⟩

lemma z0_mul (c : ℂ) {f : Point → ℂ} (hf : Integrable f dx ∧ ∫ x, f x ∂dx = 0) :
    Integrable (fun x => c * f x) dx ∧ ∫ x, c * f x ∂dx = 0 :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2, mul_zero]⟩

lemma z0_sum {f : Idx → Point → ℂ} (hf : ∀ i, Integrable (f i) dx ∧ ∫ x, f i x ∂dx = 0) :
    Integrable (fun x => ∑ i : Idx, f i x) dx ∧ ∫ x, ∑ i : Idx, f i x ∂dx = 0 :=
  ⟨integrable_finsetSum _ fun i _ => (hf i).1, by
    rw [integral_finsetSum _ fun i _ => (hf i).1]; exact Finset.sum_eq_zero fun i _ => (hf i).2⟩

/-! ## A4 -/

/-- The four families of weak-identity integrands. -/
def E1 (F : Field ℂ) (w : Jet ℂ) (i k : Idx) (x : Point) : ℂ :=
  partialD i (cψ F k) x * w.d i x k + cψ F k x * w.dd i i x k
def E2 (F : Field ℂ) (b : Point → Idx → ℝ) (w : Jet ℂ) (i k : Idx) (x : Point) : ℂ :=
  partialD i (cψb F b k i) x * w.u x k + cψb F b k i x * w.d i x k
def E3 (F : Field ℂ) (b : Point → Idx → ℝ) (w : Jet ℂ) (i k : Idx) (x : Point) : ℂ :=
  partialD i (cψb F b k k) x * w.u x i + cψb F b k k x * w.d i x i
def E4 (F : Field ℂ) (p : Pressure ℂ) (k : Idx) (x : Point) : ℂ :=
  partialD k (cψ F k) x * p.p (-x) + cψ F k x * (-p.grad (-x) k)

end KW

open MeasureTheory Filter Set VK Freq KW
open scoped ComplexConjugate NNReal

/-- **The weak identity of the shifted equation on interior trial fields** (A4): the pencil
𝒦 + z𝒩 + l(𝒯(e₁ + C_l) + 𝒯(correction l u)) applied to `jetV κ (reflectJet v)` is orthogonal to every trial
field whose tsupport lies in Ω. -/
theorem pencil_inner_interior (κ : ℝ) [Fact (0 < κ)] {l : ℝ} {u : Jet ℝ} {z : ℂ} {v : Jet ℂ}
    {φ : Point → Idx → ℝ} (hv : Shifted l u z v 0) (hu : Derivatives u) (hsol : Solenoidal u)
    (hs : SteadyCmp (correction l u) φ) (ψ : TestSol κ) (hψ : tsupport ψ.val ⊆ Ω) :
    inner ℂ (toVκ κ ψ) ((gradOp κ + z • massOp κ + (l : ℂ) • (baseTransportK κ l + transOpOfK κ (correction l u)))
      (jetV κ (reflectJet v))) = 0 := by
  obtain ⟨hZ, -, -, p, hp, heq⟩ := hv
  set w := reflectJet v with hwdef
  have hw : H1Approx w := h1Approx_reflectJet (ZDens.h1Approx_of_Z hZ)
  obtain ⟨hbm, ⟨Bt, hBt⟩, ⟨Lb, hLb⟩, hrep⟩ := btil_props hs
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
  have hsplit : (∫ x, g x ∂dx) + z * (∫ x, m x ∂dx) + (l : ℂ) * -(∫ x, t x ∂dx) =
      ∫ x, (g x + z * m x - (l : ℂ) * t x) ∂dx := by
    rw [integral_sub hgm (it.const_mul _), integral_add ig (im.const_mul z),
      integral_const_mul, integral_const_mul]
    ring
  rw [hsplit]
  -- the four families of weak identities
  have hE1 : ∀ i k, Integrable (E1 F w i k) dx ∧ ∫ x, E1 F w i k x ∂dx = 0 := fun i k => by
    obtain ⟨⟨C, hC⟩, hc, hts⟩ := cψ_test hF hψ k
    exact weak_zero (hdw.2 i i k) hC hc hts
  have hE2 : ∀ i k, Integrable (E2 F bt w i k) dx ∧ ∫ x, E2 F bt w i k x ∂dx = 0 := fun i k => by
    obtain ⟨⟨C, hC⟩, hc, hts⟩ := cψb_test hF hψ hLb hBt k i
    exact weak_zero (hdw.1 i k) hC hc hts
  have hE3 : ∀ i k, Integrable (E3 F bt w i k) dx ∧ ∫ x, E3 F bt w i k x ∂dx = 0 := fun i k => by
    obtain ⟨⟨C, hC⟩, hc, hts⟩ := cψb_test hF hψ hLb hBt k k
    exact weak_zero (hdw.1 i i) hC hc hts
  have hE4 : ∀ k, Integrable (E4 F p k) dx ∧ ∫ x, E4 F p k x ∂dx = 0 := fun k => by
    obtain ⟨⟨C, hC⟩, hc, hts⟩ := cψ_test hF hψ k
    exact weak_zero (weak_reflect_c (hp.1 k)) hC hc hts
  have hS := z0_add (z0_sub (z0_sum fun i => z0_sum fun k => hE1 i k)
    (z0_mul (l : ℂ) (z0_sum fun i => z0_sum fun k => z0_add (hE2 i k) (hE3 i k)))) (z0_sum fun k => hE4 k)
  refine (integral_congr_ae ?_).trans hS.2
  -- the pointwise identity
  have hpart : ∀ᵐ x ∂dx, ∀ i k, partialD i bt x k = u.d i (-x) k := by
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
  filter_upwards [ae_restrict_of_ae hF.ae_diff, ae_restrict_of_ae (hLb.ae_differentiableAt (μ := volume)),
    WeakPartials.mp_neg_dx.quasiMeasurePreserving.ae heq, hrep, hpart, btil_div hu hsol hs,
    div_zero_of_h1Approx hw, hF.2.2.2] with x hdF hdb hex hrx hpx hdivb hdivw hdivF
  have heq' : ∀ k, (w.dd 0 0 x k + w.dd 1 1 x k) - (l : ℂ) * ((bt x 0 : ℂ) * w.d 0 x k + (bt x 1 : ℂ) * w.d 1 x k +
      (w.u x 0 * ((partialD 0 bt x k : ℝ) : ℂ) + w.u x 1 * ((partialD 1 bt x k : ℝ) : ℂ))) - z * w.u x k =
      p.grad (-x) k := by
    intro k
    have h := hex k
    have r0 : ((bt x 0 : ℝ) : ℂ) = 1 - ((u.u (-x) 0 : ℝ) : ℂ) := by
      rw [hrx 0]; simp [e₁]
    have r1 : ((bt x 1 : ℝ) : ℂ) = -((u.u (-x) 1 : ℝ) : ℂ) := by
      rw [hrx 1]; simp [e₁]
    simp only [lin, lap, conv, Pi.zero_apply, zero_add] at h
    rw [r0, r1, hpx 0 k, hpx 1 k]
    simp only [hwdef, reflectJet]
    linear_combination h
  have hD : ((partialD 0 bt x 0 : ℝ) : ℂ) + ((partialD 1 bt x 1 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_add, hdivb, Complex.ofReal_zero]
  have hQ : conj (partialD 0 F x 0) + conj (partialD 1 F x 1) = 0 := by
    rw [← map_add, hdivF, map_zero]
  have key := pencil_algebra (l : ℂ) z (fun k => conj (F x k)) (fun i k => conj (partialD i F x k))
    (fun i => ((bt x i : ℝ) : ℂ)) (fun i k => ((partialD i bt x k : ℝ) : ℂ)) (fun k => w.u x k)
    (fun i k => w.d i x k) (fun i j k => w.dd i j x k) (p.p (-x)) (fun k => p.grad (-x) k) heq' hD hdivw hQ
  simp only [Fin.sum_univ_two] at key
  simp only [hgdef, hmdef, htdef, E1, E2, E3, E4, Fin.sum_univ_two, pd_cψ hdF, pd_cψb hdF hdb]
  simp only [cψ, cψb]
  linear_combination key

end Karman.Wake

#print axioms Karman.Wake.KW.weak_lip
#print axioms Karman.Wake.KW.btil_partial
#print axioms Karman.Wake.KW.h1Approx_reflectJet
#print axioms Karman.Wake.pencil_inner_interior
