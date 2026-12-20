import Karman.Statement
import Karman.AnnulusIneq
import Karman.BaseGradD2
import Karman.BaseKnotFacts
import Karman.RepLocOfLip
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # The weak partials of the correction are its classical partials a.e. on the annulus

If φ is a Lipschitz representative of `correction l u` (dx-a.e.), then on the annulus 1 < |x| < 1600 the classical
partials of φ agree a.e. with `correctionGrad l u`.

Steps (each a lemma below, all with respect to `Weak` of `Statement.lean`, which integrates against dx):
* `weak_of_lip`: a globally Lipschitz f has weak derivative ∂ᵢf (Rademacher + `integral_lineDeriv_mul_eq`).
* `weak_of_lipOn`: the same on an open S ⊆ Ω for f Lipschitz on a superset of S (McShane extension).
* `weak_unique`: weak derivatives on an open S ⊆ Ω are unique dx-a.e. on S.
* `weak_reflect`: x ↦ −x maps the weak derivative g of f on Ω to −g(−·) for f(−·).
* `weak_congr`, `weak_mono`, `weak_neg`, `weak_sub`: bookkeeping.
* `partialD_pi`: at a point of differentiability the k-th component of ∂ᵢφ is ∂ᵢ of the k-th component.
The base flow is Lipschitz on the disc of radius e^{ξL} > 1600 (`BaseStream.baseGrad_lipschitz` from the knot facts).
-/

noncomputable section
namespace Karman.Wake
namespace WeakPartials
open MeasureTheory Set Filter
open scoped Topology ContDiff

/-! ## Geometry -/

lemma radius_cont : Continuous radius := by
  unfold radius; fun_prop

lemma isOpen_Ω' : IsOpen Ω := isOpen_lt continuous_const radius_cont

lemma isOpen_A : IsOpen (Annulus.annulus 1600) :=
  (isOpen_lt continuous_const radius_cont).inter (isOpen_lt radius_cont continuous_const)

lemma A_sub : Annulus.annulus 1600 ⊆ Ω := fun _ hx => hx.1

lemma radius_neg (x : Point) : radius (-x) = radius x := by
  unfold radius; simp [Prod.fst_neg, Prod.snd_neg]

lemma neg_preimage_Ω : (Neg.neg : Point → Point) ⁻¹' Ω = Ω := by
  ext x; show 1 < radius (-x) ↔ 1 < radius x; rw [radius_neg]

lemma ξL_ge : (8 : ℝ) ≤ TrialStream.ξL := by
  have h : TrialStream.bxNum.getD 536 0 = 3443854564649496576 := by decide +kernel
  unfold TrialStream.ξL; rw [TrialStream.bx, h]; norm_num

lemma exp_ξL_gt : (1600 : ℝ) < Real.exp TrialStream.ξL := by
  have h1 := Real.exp_one_gt_d9
  have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (1600 : ℝ) < Real.exp 8 := by
    rw [h8]
    calc (1600 : ℝ) < 2.7182818283 ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1.le 8
  exact h2.trans_le (Real.exp_le_exp.2 ξL_ge)

lemma A_sub_disc : Annulus.annulus 1600 ⊆ Seam.disc (Real.exp TrialStream.ξL) := fun x hx => by
  show Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ Real.exp TrialStream.ξL
  exact (lt_trans hx.2 exp_ξL_gt).le

/-! ## Test functions -/

lemma pd_cont {ψ : Point → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Idx) : Continuous (partialD i ψ) :=
  (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma pd_hcs {ψ : Point → ℝ} (hψ : HasCompactSupport ψ) (i : Idx) : HasCompactSupport (partialD i ψ) :=
  hψ.fderiv_apply (𝕜 := ℝ) (axis i)

lemma pd_tsupp {ψ : Point → ℝ} (i : Idx) : tsupport (partialD i ψ) ⊆ tsupport ψ :=
  tsupport_fderiv_apply_subset ℝ (axis i)

lemma pd_zero {ψ : Point → ℝ} (i : Idx) {x : Point} (hx : x ∉ tsupport ψ) : partialD i ψ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (pd_tsupp i h)

/-- χ • g is dx-integrable for χ continuous with compact support in the open S and g locally integrable on S. -/
lemma integrable_test {S : Set Point} {g : Point → ℝ} (hg : LocallyIntegrableOn g S dx)
    {χ : Point → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) (hsub : tsupport χ ⊆ S) :
    Integrable (fun x => χ x • g x) dx := by
  have h1 : IntegrableOn g (tsupport χ) dx := hg.integrableOn_compact_subset hsub hc
  have h2 := h1.continuousOn_smul hχ.continuousOn hc
  exact (integrableOn_iff_integrable_of_support_subset
    ((Function.support_smul_subset_left χ g).trans (subset_tsupport χ))).mp h2

/-! ## Bookkeeping for `Weak` -/

lemma weak_mono {i : Idx} {f g : Point → ℝ} {S T : Set Point} (h : Weak i f g S) (hT : T ⊆ S) :
    Weak i f g T :=
  ⟨h.1.mono_set hT, h.2.1.mono_set hT, fun ψ h1 h2 h3 => h.2.2 ψ h1 h2 (h3.trans hT)⟩

lemma weak_congr {i : Idx} {f g f' g' : Point → ℝ} {S : Set Point} (hS : IsOpen S) (h : Weak i f g S)
    (hf : ∀ᵐ x ∂dx, x ∈ S → f x = f' x) (hg : ∀ᵐ x ∂dx, x ∈ S → g x = g' x) : Weak i f' g' S := by
  refine ⟨h.1.congr ((ae_restrict_iff' hS.measurableSet).2 hf),
    h.2.1.congr ((ae_restrict_iff' hS.measurableSet).2 hg), fun ψ h1 h2 h3 => ?_⟩
  have e1 : (∫ x, partialD i ψ x • f' x ∂dx) = ∫ x, partialD i ψ x • f x ∂dx := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    by_cases hxS : x ∈ S
    · rw [hx hxS]
    · rw [pd_zero i fun h => hxS (h3 h), zero_smul, zero_smul]
  have e2 : (∫ x, ψ x • g' x ∂dx) = ∫ x, ψ x • g x ∂dx := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    by_cases hxS : x ∈ S
    · rw [hx hxS]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hxS (h3 h), zero_smul, zero_smul]
  rw [e1, e2]; exact h.2.2 ψ h1 h2 h3

lemma weak_neg {i : Idx} {f g : Point → ℝ} {S : Set Point} (h : Weak i f g S) :
    Weak i (fun x => -f x) (fun x => -g x) S := by
  refine ⟨h.1.neg, h.2.1.neg, fun ψ h1 h2 h3 => ?_⟩
  have := h.2.2 ψ h1 h2 h3
  simp only [smul_neg, integral_neg, this]

lemma weak_sub {i : Idx} {f g f' g' : Point → ℝ} {S : Set Point} (h : Weak i f g S) (h' : Weak i f' g' S) :
    Weak i (fun x => f x - f' x) (fun x => g x - g' x) S := by
  refine ⟨h.1.sub h'.1, h.2.1.sub h'.2.1, fun ψ h1 h2 h3 => ?_⟩
  have c1 := pd_cont h1 i
  have s1 := pd_hcs h2 i
  have t1 : tsupport (partialD i ψ) ⊆ S := (pd_tsupp i).trans h3
  simp only [smul_sub]
  rw [integral_sub (integrable_test h.1 c1 s1 t1) (integrable_test h'.1 c1 s1 t1),
    integral_sub (integrable_test h.2.1 h1.continuous h2 h3) (integrable_test h'.2.1 h1.continuous h2 h3),
    h.2.2 ψ h1 h2 h3, h'.2.2 ψ h1 h2 h3]
  ring

/-- **Uniqueness of weak derivatives** on an open set. -/
lemma weak_unique {i : Idx} {f g g' : Point → ℝ} {S : Set Point} (hS : IsOpen S) (h : Weak i f g S)
    (h' : Weak i f g' S) : ∀ᵐ x ∂dx, x ∈ S → g x = g' x := by
  have key := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := dx) (h.2.1.sub h'.2.1)
    fun ψ h1 h2 h3 => by
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (integrable_test h.2.1 h1.continuous h2 h3)
        (integrable_test h'.2.1 h1.continuous h2 h3)]
      have a := h.2.2 ψ h1 h2 h3
      have b := h'.2.2 ψ h1 h2 h3
      linarith
  filter_upwards [key] with x hx hxS
  exact sub_eq_zero.1 (hx hxS)

/-! ## Lipschitz functions -/

lemma lio_dx {f : Point → ℝ} (hf : LocallyIntegrable f volume) (S : Set Point) :
    LocallyIntegrableOn f S dx :=
  (hf.locallyIntegrableOn S).mono_measure Measure.restrict_le_self

lemma lip_pd_li {f : Point → ℝ} {K : NNReal} (hf : LipschitzWith K f) (i : Idx) :
    LocallyIntegrable (partialD i f) volume :=
  (hf.locallyIntegrable_lineDeriv (axis i)).congr (by
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
    exact hx.lineDeriv_eq_fderiv)

/-- Integration by parts against a test function, for f Lipschitz (over Lebesgue measure). -/
lemma lip_ibp {f : Point → ℝ} {K : NNReal} (hf : LipschitzWith K f) {ψ : Point → ℝ}
    (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) (i : Idx) :
    (∫ x, partialD i ψ x * f x) = -∫ x, ψ x * partialD i f x := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h2 h1 (by simp)
  have hI := hf.integral_lineDeriv_mul_eq (μ := volume) hC h2 (axis i)
  have hψd : ∀ x, lineDeriv ℝ ψ x (-axis i) = -partialD i ψ x := fun x => by
    rw [((h1.differentiable (by simp)) x).lineDeriv_eq_fderiv, map_neg]; rfl
  have hfd : (fun x => lineDeriv ℝ f x (axis i) * ψ x) =ᵐ[volume] fun x => ψ x * partialD i f x := by
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv, mul_comm]; rfl
  rw [integral_congr_ae hfd] at hI
  simp only [hψd, neg_mul, integral_neg] at hI
  linarith

/-- **A Lipschitz function has its classical partial as weak derivative** on any S ⊆ Ω. -/
lemma weak_of_lip {f : Point → ℝ} {K : NNReal} (hf : LipschitzWith K f) (i : Idx) {S : Set Point}
    (hSΩ : S ⊆ Ω) : Weak i f (partialD i f) S := by
  refine ⟨lio_dx hf.continuous.locallyIntegrable S, lio_dx (lip_pd_li hf i) S, fun ψ h1 h2 h3 => ?_⟩
  have e1 : (∫ x, partialD i ψ x • f x ∂dx) = ∫ x, partialD i ψ x * f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [pd_zero i fun h => hx (hSΩ (h3 h)), zero_smul]
  have e2 : (∫ x, ψ x • partialD i f x ∂dx) = ∫ x, ψ x * partialD i f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hSΩ (h3 h)), zero_smul]
  rw [e1, e2]; exact lip_ibp hf h1 h2 i

/-- The same for f Lipschitz on a superset T of the open S ⊆ Ω. -/
lemma weak_of_lipOn {f : Point → ℝ} {S T : Set Point} (hS : IsOpen S) (hSΩ : S ⊆ Ω) (hST : S ⊆ T)
    {K : NNReal} (hf : LipschitzOnWith K f T) (i : Idx) : Weak i f (partialD i f) S := by
  obtain ⟨g, hg, hgf⟩ := hf.extend_real
  refine weak_congr hS (weak_of_lip hg i hSΩ) (Filter.Eventually.of_forall fun x hx => (hgf (hST hx)).symm)
    (Filter.Eventually.of_forall fun x hx => ?_)
  have hE : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hS.mem_nhds hx) fun y hy => (hgf (hST hy)).symm
  show fderiv ℝ g x (axis i) = fderiv ℝ f x (axis i)
  rw [hE.fderiv_eq]

/-- A map with components Lipschitz on T ⊇ S (S open) is differentiable at a.e. point of S. -/
lemma ae_diff_on {f : Point → Idx → ℝ} {S T : Set Point} (hS : IsOpen S) (hST : S ⊆ T) {K : NNReal}
    (hf : ∀ k, LipschitzOnWith K (fun x => f x k) T) :
    ∀ᵐ x ∂(volume : Measure Point), x ∈ S → DifferentiableAt ℝ f x := by
  choose e he hef using fun k => (hf k).extend_real
  have hae : ∀ᵐ x ∂(volume : Measure Point), ∀ k, DifferentiableAt ℝ (e k) x :=
    ae_all_iff.2 fun k => (he k).ae_differentiableAt
  filter_upwards [hae] with x hx hxS
  refine differentiableAt_pi.2 fun k => (hx k).congr_of_eventuallyEq ?_
  exact Filter.eventuallyEq_of_mem (hS.mem_nhds hxS) fun y hy => hef k (hST hy)

/-- At a point of differentiability, the k-th component of ∂ᵢφ is ∂ᵢ of the k-th component. -/
lemma partialD_pi {f : Point → Idx → ℝ} {x : Point} (hf : DifferentiableAt ℝ f x) (i k : Idx) :
    partialD i f x k = partialD i (fun y => f y k) x := by
  have h : HasFDerivAt (fun y => f y k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k).hasFDerivAt.comp x hf.hasFDerivAt
  unfold partialD; rw [h.fderiv]; rfl

/-! ## Reflection x ↦ −x -/

lemma memb_neg : MeasurableEmbedding (Neg.neg : Point → Point) :=
  (MeasurableEquiv.neg Point).measurableEmbedding

lemma mp_neg_dx : MeasurePreserving (Neg.neg : Point → Point) dx dx := by
  have h := (Measure.measurePreserving_neg (volume : Measure Point)).restrict_preimage
    isOpen_Ω'.measurableSet
  rw [neg_preimage_Ω] at h
  exact h

lemma lio_neg {f : Point → ℝ} (hf : LocallyIntegrableOn f Ω dx) :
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

lemma pd_comp_neg {ψ : Point → ℝ} (hψ : Differentiable ℝ ψ) (i : Idx) (y : Point) :
    partialD i (fun x => ψ (-x)) y = -partialD i ψ (-y) := by
  have h : HasFDerivAt (fun x => ψ (-x)) ((fderiv ℝ ψ (-y)).comp (-ContinuousLinearMap.id ℝ Point)) y :=
    HasFDerivAt.comp (g := ψ) (f := fun x : Point => -x) y (hψ (-y)).hasFDerivAt (hasFDerivAt_id y).neg
  unfold partialD; rw [h.fderiv]; simp

/-- **Reflection**: if g is the weak derivative of f on Ω, then −g(−·) is that of f(−·). -/
lemma weak_reflect {i : Idx} {f g : Point → ℝ} (h : Weak i f g Ω) :
    Weak i (fun x => f (-x)) (fun x => -g (-x)) Ω := by
  refine ⟨lio_neg h.1, (lio_neg h.2.1).neg, fun ψ h1 h2 h3 => ?_⟩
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

/-! ## The base flow -/

lemma baseFlow_lipOn (l : ℝ) {L : NNReal} {T : Set Point} (hL : LipschitzOnWith L (fderiv ℝ (baseStream l)) T) :
    ∀ k, LipschitzOnWith L (fun x => baseFlow l x k) T := by
  have h0 := RepLoc.lipOn_apply hL ((0 : ℝ), (1 : ℝ)) (by rw [Prod.norm_def]; simp)
  have h1 := RepLoc.lipOn_apply hL ((1 : ℝ), (0 : ℝ)) (by rw [Prod.norm_def]; simp)
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    show dist (baseFlow l x 0) (baseFlow l y 0) ≤ _
    rw [(baseFlow_stream l x).1, (baseFlow_stream l y).1, dist_sub_right]
    exact h0.dist_le_mul x hx y hy
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    show dist (baseFlow l x 1) (baseFlow l y 1) ≤ _
    rw [(baseFlow_stream l x).2, (baseFlow_stream l y).2, dist_neg_neg]
    exact h1.dist_le_mul x hx y hy

end WeakPartials

open MeasureTheory

open WeakPartials in
/-- **The classical partials of a Lipschitz representative of the correction are `correctionGrad`**, a.e. on the
annulus 1 < |x| < 1600. -/
theorem correction_partials (l : ℝ) (u : Jet ℝ) (hu : Derivatives u)
    (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ) (hφg : φ =ᵐ[dx] correction l u) :
    ∀ i k, (fun x => partialD i φ x k) =ᵐ[volume.restrict (Annulus.annulus 1600)]
      fun x => correctionGrad l u i x k := by
  intro i k
  obtain ⟨L, hL⟩ := BaseStream.baseGrad_lipschitz Base.radialKnotsData Base.angularKnotsData
    Base.wallKnotData Base.axisKnotData l
  have hbL := baseFlow_lipOn l hL
  have hwu : Weak i (fun x => u.u (-x) k) (fun x => -u.d i (-x) k) (Annulus.annulus 1600) :=
    weak_mono (weak_reflect (hu.1 i k)) A_sub
  have hwb : Weak i (fun x => baseFlow l x k) (partialD i (fun x => baseFlow l x k)) (Annulus.annulus 1600) :=
    weak_of_lipOn isOpen_A A_sub A_sub_disc (hbL k) i
  have hwc : Weak i (fun x => correction l u x k)
      (fun x => u.d i (-x) k - partialD i (fun x => baseFlow l x k) x) (Annulus.annulus 1600) := by
    have h2 := weak_sub (weak_neg hwu) hwb
    simp only [neg_neg] at h2
    exact h2
  have hφk : LipschitzWith (1 * K) (fun x => φ x k) :=
    (LipschitzWith.eval (α := fun _ : Idx => ℝ) k).comp hφ
  have hwφ : Weak i (fun x => correction l u x k) (partialD i fun x => φ x k) (Annulus.annulus 1600) :=
    weak_congr isOpen_A (weak_of_lip hφk i A_sub)
      (by filter_upwards [hφg] with x hx _; rw [hx])
      (Filter.Eventually.of_forall fun _ _ => rfl)
  have huniq := weak_unique isOpen_A hwφ hwc
  have h1 := (ae_restrict_iff' isOpen_Ω'.measurableSet).1 huniq
  have h2 := hφ.ae_differentiableAt (μ := volume)
  have h3 := ae_diff_on (f := baseFlow l) isOpen_A A_sub_disc hbL
  show ∀ᵐ x ∂(volume.restrict (Annulus.annulus 1600)), partialD i φ x k = correctionGrad l u i x k
  rw [ae_restrict_iff' isOpen_A.measurableSet]
  filter_upwards [h1, h2, h3] with x h1x h2x h3x hxA
  rw [partialD_pi h2x, h1x (A_sub hxA) hxA]
  show _ = u.d i (-x) k - partialD i (baseFlow l) x k
  rw [partialD_pi (h3x hxA)]

end Karman.Wake

#print axioms Karman.Wake.correction_partials
