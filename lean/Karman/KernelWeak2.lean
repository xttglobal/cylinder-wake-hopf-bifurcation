import Karman.KernelWeak1
import Karman.ZDensity8
import Karman.BaseLipGlobal
import Karman.CentreSplit

/-! # Reflection of jets and the derivative of the transport representative (A2, A3 of
`notes/lean/kernel-weak-spec.md`)

A2. `reflectJet v` is the jet x ↦ v(−x): ṽ(x) = v(−x), ∂ᵢṽ(x) = −(∂ᵢv)(−x), ∂ᵢ∂ⱼṽ(x) = (∂ᵢ∂ⱼv)(−x).
* `h1Approx_reflectJet`: H¹-approximability is preserved (tests reflect to tests, L² norms are invariant).
* `weak_reflect_c`, `weak_neg_c`: complex versions of `WeakPartials.weak_reflect`, `weak_neg`.
* `derivs_reflectJet`: the weak-derivative clauses of `Derivatives` hold for the reflection.
* `ae_zero_of_reflectJet`: ṽ = 0 a.e. forces v = 0 a.e.
* `div_zero_of_h1Approx`: an H¹-approximable jet has ∂₀v₀ + ∂₁v₁ = 0 a.e. (L² limit of zero divergences).

A3. The Lipschitz representative b̃ = `btil l φ` = `centreField l` + φ of the transport field e₁ − u(−x)
(φ the Lipschitz representative of `correction l u` given by `SteadyCmp`):
* `btil_props`: measurable, bounded, Lipschitz, and b̃(x) = e₁ − u(−x) dx-a.e.
* `btil_partial`: ∂ᵢb̃ₖ(x) = (∂ᵢuₖ)(−x) dx-a.e. (from `Derivatives u`);
* `btil_div`: ∂₀b̃₀ + ∂₁b̃₁ = 0 dx-a.e. (with `Solenoidal u`).
-/

noncomputable section
namespace Karman.Wake

/-- The reflection x ↦ −x of a jet. -/
def reflectJet {𝕜 : Type} [RCLike 𝕜] (v : Jet 𝕜) : Jet 𝕜 :=
  ⟨fun x k => v.u (-x) k, fun i x k => -v.d i (-x) k, fun i j x k => v.dd i j (-x) k⟩

namespace KW
open MeasureTheory Filter Set
open scoped Topology ContDiff ComplexConjugate NNReal
open WeakPartials

/-! ## Complex weak derivatives under reflection -/

lemma lio_neg_c {f : Point → ℂ} (hf : LocallyIntegrableOn f Ω dx) :
    LocallyIntegrableOn (fun x => f (-x)) Ω dx := by
  rw [locallyIntegrableOn_iff isOpen_Ω'.isLocallyClosed] at hf ⊢
  intro k hk hkc
  have hk' : (Neg.neg : Point → Point) ⁻¹' k ⊆ Ω := fun x hx => by
    have h : -x ∈ Ω := hk hx
    rw [← neg_preimage_Ω]; exact h
  have hc : IsCompact ((Neg.neg : Point → Point) ⁻¹' k) := hkc.neg
  have h := hf _ hk' hc
  have e : k = (Neg.neg : Point → Point) ⁻¹' ((Neg.neg : Point → Point) ⁻¹' k) := by
    ext x; simp
  rw [e]
  exact (mp_neg_dx.integrableOn_comp_preimage memb_neg).2 h

lemma weak_neg_c {i : Idx} {f g : Point → ℂ} (h : Weak i f g) :
    Weak i (fun x => -f x) (fun x => -g x) := by
  refine ⟨h.1.neg, h.2.1.neg, fun ψ h1 h2 h3 => ?_⟩
  have := h.2.2 ψ h1 h2 h3
  simp only [smul_neg, integral_neg, this]

/-- **Reflection** (complex): if g is the weak derivative of f on Ω, then −g(−·) is that of f(−·). -/
lemma weak_reflect_c {i : Idx} {f g : Point → ℂ} (h : Weak i f g) :
    Weak i (fun x => f (-x)) (fun x => -g (-x)) := by
  refine ⟨lio_neg_c h.1, (lio_neg_c h.2.1).neg, fun ψ h1 h2 h3 => ?_⟩
  have h1' : ContDiff ℝ ∞ (fun x : Point => ψ (-x)) := h1.comp contDiff_neg
  have h2' : HasCompactSupport (fun x : Point => ψ (-x)) := h2.comp_homeomorph (Homeomorph.neg Point)
  have h3' : tsupport (fun x : Point => ψ (-x)) ⊆ Ω := fun x hx => by
    have hm : -x ∈ tsupport ψ := tsupport_comp_subset_preimage ψ continuous_neg hx
    have h4 : 1 < radius (-x) := h3 hm
    show 1 < radius x
    rwa [radius_neg] at h4
  have key : (∫ x, partialD i (fun x => ψ (-x)) x • f x ∂dx) = -∫ x, ψ (-x) • g x ∂dx :=
    h.2.2 _ h1' h2' h3'
  have r1 : (∫ x, partialD i ψ x • f (-x) ∂dx) = ∫ y, partialD i ψ (-y) • f y ∂dx := by
    have := mp_neg_dx.integral_comp memb_neg (fun y => partialD i ψ (-y) • f y)
    simpa only [neg_neg] using this
  have r2 : (∫ y, ψ (-y) • g y ∂dx) = ∫ x, ψ x • g (-x) ∂dx := by
    have := mp_neg_dx.integral_comp memb_neg (fun x => ψ x • g (-x))
    simpa only [neg_neg] using this
  have r3 : (∫ y, partialD i ψ (-y) • f y ∂dx) = -∫ y, partialD i (fun x => ψ (-x)) y • f y ∂dx := by
    rw [← integral_neg]
    congr 1; ext y
    rw [pd_comp_neg (h1.differentiable (by simp)) i y, neg_smul, neg_neg]
  simp only [smul_neg, integral_neg, neg_neg]
  rw [r1, r3, key, neg_neg, r2]

/-! ## Reflection of tests and of L² norms -/

lemma pd_comp_neg_E {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : Point → E}
    (hψ : Differentiable ℝ ψ) (i : Idx) (y : Point) :
    partialD i (fun x => ψ (-x)) y = -partialD i ψ (-y) := by
  have h : HasFDerivAt (fun x => ψ (-x)) ((fderiv ℝ ψ (-y)).comp (-ContinuousLinearMap.id ℝ Point)) y :=
    HasFDerivAt.comp (g := ψ) (f := fun x : Point => -x) y (hψ (-y)).hasFDerivAt (hasFDerivAt_id y).neg
  unfold partialD; rw [h.fderiv]; simp

lemma test_reflect {φ : Field ℂ} (hφ : Test φ) : Test (fun x => φ (-x)) := by
  refine ⟨hφ.1.comp contDiff_neg, hφ.2.1.comp_homeomorph (Homeomorph.neg Point), fun x hx => ?_,
    fun x => ?_⟩
  · have hm : -x ∈ tsupport φ := tsupport_comp_subset_preimage φ continuous_neg hx
    have h4 : 1 < radius (-x) := hφ.2.2.1 hm
    show 1 < radius x
    rwa [radius_neg] at h4
  · have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
    rw [pd_comp_neg_E hd, pd_comp_neg_E hd, Pi.neg_apply, Pi.neg_apply, ← neg_add, hφ.2.2.2 (-x), neg_zero]

lemma lpNorm_comp_neg {E : Type} [NormedAddCommGroup E] {F : Point → E} (hF : AEStronglyMeasurable F dx)
    (p : ENNReal) : lpNorm (fun x => F (-x)) p dx = lpNorm F p dx := by
  have h1 : AEStronglyMeasurable (fun x => F (-x)) dx := hF.comp_measurePreserving mp_neg_dx
  rw [← toReal_eLpNorm hF, ← toReal_eLpNorm h1]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hF mp_neg_dx)

lemma continuous_pd_test {φ : Field ℂ} (hφ : Test φ) (i : Idx) : Continuous (partialD i φ) :=
  (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- **H¹-approximability is preserved by reflection.** -/
theorem h1Approx_reflectJet {v : Jet ℂ} (hv : VK.H1Approx v) : VK.H1Approx (reflectJet v) := by
  refine ⟨hv.1.comp_measurePreserving mp_neg_dx, fun i => ((hv.2.1 i).comp_measurePreserving mp_neg_dx).neg,
    fun ε hε => ?_⟩
  obtain ⟨φ, hφ, hd, hu⟩ := hv.2.2 ε hε
  refine ⟨fun x => φ (-x), test_reflect hφ, fun i => ?_, ?_⟩
  · have hG : AEStronglyMeasurable (v.d i - partialD i φ) dx :=
      (hv.2.1 i).1.sub (continuous_pd_test hφ i).aestronglyMeasurable
    have e : (reflectJet v).d i - partialD i (fun x => φ (-x)) = fun x => -((v.d i - partialD i φ) (-x)) := by
      funext x k
      simp only [reflectJet, Pi.sub_apply, Pi.neg_apply, pd_comp_neg_E (hφ.1.differentiable (by simp))]
      ring
    rw [e, lpNorm_fun_neg, lpNorm_comp_neg hG]
    exact hd i
  · have hG : AEStronglyMeasurable (v.u - φ) dx := hv.1.1.sub hφ.1.continuous.aestronglyMeasurable
    have e : (reflectJet v).u - (fun x => φ (-x)) = fun x => (v.u - φ) (-x) := by
      funext x k; rfl
    rw [e, lpNorm_comp_neg hG]
    exact hu

/-- The reflection vanishing a.e. forces the jet to vanish a.e. -/
theorem ae_zero_of_reflectJet {v : Jet ℂ} (h : (reflectJet v).u =ᵐ[dx] 0) : v.u =ᵐ[dx] 0 := by
  have h' : ∀ᵐ y ∂dx, v.u (-y) = 0 := by
    filter_upwards [h] with y hy
    funext k
    exact congrFun hy k
  filter_upwards [mp_neg_dx.quasiMeasurePreserving.ae h'] with x hx
  rw [Pi.zero_apply]
  simpa only [neg_neg] using hx

/-- The weak-derivative clauses of `Derivatives` for the reflection. -/
theorem derivs_reflectJet {v : Jet ℂ} (hv : Derivatives v) :
    (∀ i k, Weak i (fun x => (reflectJet v).u x k) (fun x => (reflectJet v).d i x k)) ∧
    ∀ i j k, Weak i (fun x => (reflectJet v).d j x k) (fun x => (reflectJet v).dd i j x k) := by
  refine ⟨fun i k => weak_reflect_c (hv.1 i k), fun i j k => ?_⟩
  have h := weak_neg_c (weak_reflect_c (hv.2 i j k))
  simp only [neg_neg] at h
  exact h

lemma memLp_comp {F : Field ℂ} (hF : MemLp F 2 dx) (k : Idx) : MemLp (fun x => F x k) 2 dx :=
  MemLp.of_le hF ((continuous_apply k).comp_aestronglyMeasurable hF.1)
    (ae_of_all _ fun x => norm_le_pi_norm (F x) k)

/-- **Divergence zero** for an H¹-approximable jet: the L² limit of the zero divergences of tests. -/
theorem div_zero_of_h1Approx {v : Jet ℂ} (hv : VK.H1Approx v) : ∀ᵐ x ∂dx, v.d 0 x 0 + v.d 1 x 1 = 0 := by
  set D : Point → ℂ := fun x => v.d 0 x 0 + v.d 1 x 1
  have hD : MemLp D 2 dx := (memLp_comp (hv.2.1 0) 0).add (memLp_comp (hv.2.1 1) 1)
  have hle : ∀ ε > 0, lpNorm D 2 dx ≤ 2 * ε := by
    intro ε hε
    obtain ⟨φ, hφ, hd, -⟩ := hv.2.2 ε hε
    have hG : ∀ i, MemLp (v.d i - partialD i φ) 2 dx := fun i =>
      (hv.2.1 i).sub (VK.memLp_partialD_test hφ i)
    have e : D = (fun x => (v.d 0 - partialD 0 φ) x 0) + (fun x => (v.d 1 - partialD 1 φ) x 1) := by
      funext x
      have h0 := hφ.2.2.2 x
      simp only [D, Pi.add_apply, Pi.sub_apply]
      linear_combination h0
    have hc : ∀ i k, lpNorm (fun x => (v.d i - partialD i φ) x k) 2 dx ≤ lpNorm (v.d i - partialD i φ) 2 dx :=
      fun i k => by
        rw [← lpNorm_norm (hG i).1]
        exact lpNorm_mono_real (hG i).norm fun x => norm_le_pi_norm _ k
    rw [e]
    refine (lpNorm_add_le (memLp_comp (hG 0) 0) (by norm_num)).trans ?_
    linarith [hc 0 0, hc 1 1, hd 0, hd 1]
  have h0 : lpNorm D 2 dx = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) lpNorm_nonneg
    have := hle (ε / 2) (by positivity)
    linarith
  have := (lpNorm_eq_zero hD two_ne_zero).1 h0
  filter_upwards [this] with x hx
  exact hx

/-! ## A3: the representative of the transport field -/

/-- b̃ = `centreField l` + φ, a Lipschitz representative of e₁ − u(−x). -/
def btil (l : ℝ) (φ : Point → Idx → ℝ) : Point → Idx → ℝ := centreField l + φ

theorem btil_props {l : ℝ} {u : Jet ℝ} {φ : Point → Idx → ℝ} (hs : SteadyCmp (correction l u) φ) :
    Measurable (btil l φ) ∧ (∃ B : ℝ, ∀ x k, |btil l φ x k| ≤ B) ∧ (∃ L : ℝ≥0, LipschitzWith L (btil l φ)) ∧
      ∀ᵐ x ∂dx, ∀ k, btil l φ x k = e₁ k - u.u (-x) k := by
  obtain ⟨hm, ⟨B, hB⟩, ⟨Lc, hLc⟩, -, -⟩ := centreField_props Base.radialKnotsData Base.angularKnotsData
    Base.wallKnotData Base.axisKnotData l
  obtain ⟨B', hB'⟩ := hs.bdd
  obtain ⟨Lφ, hLφ⟩ := hs.lip
  refine ⟨hm.add hs.meas, ⟨B + B', fun x k => (abs_add_le _ _).trans (add_le_add (hB x k) (hB' x k))⟩,
    ⟨Lc + Lφ, hLc.add hLφ⟩, ?_⟩
  filter_upwards [hs.ae] with x hx k
  simp only [btil, Pi.add_apply, centreField, hx, correction, Pi.sub_apply, Pi.neg_apply]
  ring

/-- **The derivative of the representative**: ∂ᵢb̃ₖ(x) = (∂ᵢuₖ)(−x) for dx-a.e. x. -/
theorem btil_partial {l : ℝ} {u : Jet ℝ} {φ : Point → Idx → ℝ} (hu : Derivatives u)
    (hs : SteadyCmp (correction l u) φ) (i k : Idx) :
    ∀ᵐ x ∂dx, partialD i (btil l φ) x k = u.d i (-x) k := by
  obtain ⟨-, -, ⟨L, hL⟩, hrep⟩ := btil_props hs
  have hk : LipschitzWith (1 * L) (fun x => btil l φ x k) :=
    (LipschitzWith.eval (α := fun _ : Idx => ℝ) k).comp hL
  have w1 : Weak i (fun x => btil l φ x k) (partialD i fun x => btil l φ x k) := weak_of_lip hk i subset_rfl
  have wc : Weak i (fun _ : Point => e₁ k) (fun _ => (0 : ℝ)) :=
    weak_congr isOpen_Ω' (weak_of_lip (LipschitzWith.const (e₁ k)) i subset_rfl)
      (ae_of_all _ fun _ _ => rfl) (ae_of_all _ fun x _ => by simp [partialD])
  have w2 : Weak i (fun x => e₁ k - u.u (-x) k) (fun x => u.d i (-x) k) :=
    weak_congr isOpen_Ω' (weak_sub wc (weak_reflect (hu.1 i k))) (ae_of_all _ fun _ _ => rfl)
      (ae_of_all _ fun x _ => by ring)
  have w1' : Weak i (fun x => e₁ k - u.u (-x) k) (partialD i fun x => btil l φ x k) :=
    weak_congr isOpen_Ω' w1 (by filter_upwards [hrep] with x hx _; exact hx k) (ae_of_all _ fun _ _ => rfl)
  have huniq := weak_unique isOpen_Ω' w1' w2
  filter_upwards [huniq, ae_restrict_of_ae (hL.ae_differentiableAt (μ := volume)),
    ae_restrict_mem isOpen_Ω'.measurableSet] with x h1 h2 h3
  rw [partialD_pi h2, h1 h3]

/-- **Divergence of the representative**: ∂₀b̃₀ + ∂₁b̃₁ = 0 for dx-a.e. x. -/
theorem btil_div {l : ℝ} {u : Jet ℝ} {φ : Point → Idx → ℝ} (hu : Derivatives u) (hsol : Solenoidal u)
    (hs : SteadyCmp (correction l u) φ) :
    ∀ᵐ x ∂dx, partialD 0 (btil l φ) x 0 + partialD 1 (btil l φ) x 1 = 0 := by
  filter_upwards [btil_partial hu hs 0 0, btil_partial hu hs 1 1,
    mp_neg_dx.quasiMeasurePreserving.ae hsol] with x h0 h1 h2
  rw [h0, h1]; exact h2

end KW
end Karman.Wake

#print axioms Karman.Wake.KW.h1Approx_reflectJet
#print axioms Karman.Wake.KW.ae_zero_of_reflectJet
#print axioms Karman.Wake.KW.derivs_reflectJet
#print axioms Karman.Wake.KW.div_zero_of_h1Approx
#print axioms Karman.Wake.KW.btil_partial
#print axioms Karman.Wake.KW.btil_div
