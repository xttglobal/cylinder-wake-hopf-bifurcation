import Karman.ConvRep
import Karman.FrozenHolo
import Karman.BaseExtra

/-!
# The operator in `BaseRem` is transport by the base remainder

`notes/lean/baserem-plan.md`, step 1. With s = (z − λ_c)/H0,
C = baseTransport l + 𝒯_ℂ(C(z) − C(l)) − baseTransport λ_c − s·convT₁ = 𝒯_ℂ(β′), where β′ is a measurable,
essentially bounded field equal a.e. to `baseBeta z` (C(z) − C(λ_c) − (z − λ_c) ∂_zC(λ_c)). Ingredients:
convT₁ = H0·𝒯(d) with d a bounded measurable representative of Re ∂_zC(λ_c) (uniqueness of the derivative,
`hasDerivAt_transOpOf`), and ∂_zC(λ_c) real a.e. (C is real on the real axis).
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology

lemma LC_pos' : (0 : ℝ) < LC := by norm_num [LC]

/-- The holomorphy datum at λ_c used throughout. -/
def holoM : ℝ := (baseHolo (l := LC) (R := 1) one_pos (by norm_num [LC])).choose

lemma holoM_spec : BaseHolo LC 1 holoM :=
  (baseHolo (l := LC) (R := 1) one_pos (by norm_num [LC])).choose_spec

lemma LC_mem_ball : ((LC : ℝ) : ℂ) ∈ ball (LC : ℂ) 1 := mem_ball_self one_pos

/-- A measurable representative of Re ∂_zC(λ_c), truncated at the Cauchy bound. -/
def dRaw : Point → Idx → ℝ := (aemeasurable_derivField holoM_spec LC_mem_ball).mk _

def dCut : ℝ := holoM / (1 / 2)

def dLC : Point → Idx → ℝ := {x | ∀ k, |dRaw x k| ≤ dCut}.indicator dRaw

lemma measurable_dRaw : Measurable dRaw := (aemeasurable_derivField holoM_spec LC_mem_ball).measurable_mk

lemma measurable_dLC : Measurable dLC :=
  measurable_dRaw.indicator (measurableSet_bounded measurable_dRaw dCut)

lemma dLC_le : ∀ x k, |dLC x k| ≤ max dCut 0 := fun x k => by
  by_cases hx : x ∈ {x | ∀ k, |dRaw x k| ≤ dCut}
  · simp only [dLC, Set.indicator_of_mem hx]; exact (hx k).trans (le_max_left _ _)
  · simp only [dLC, Set.indicator_of_notMem hx]; simp

lemma dLC_ae : ∀ᵐ x ∂(volume : Measure Point), ∀ k,
    dLC x k = (deriv (fun z => Base.baseFlowC z x k) (LC : ℂ)).re := by
  have hmk := (aemeasurable_derivField holoM_spec LC_mem_ball).ae_eq_mk
  filter_upwards [hmk, holoM_spec] with x hx hxH k
  have hD : dRaw x = fun k => (deriv (fun z => Base.baseFlowC z x k) (LC : ℂ)).re := hx.symm
  have hbd : ∀ k, |dRaw x k| ≤ dCut := fun k => by
    rw [hD]
    exact (Complex.abs_re_le_norm _).trans
      (cauchy_half one_pos (hxH k).1 (hxH k).2 (mem_ball_self (by norm_num)))
  simp only [dLC, Set.indicator_of_mem (show x ∈ {x | ∀ k, |dRaw x k| ≤ dCut} from hbd), hD]

/-- ∂_zC(λ_c)(x) is real for a.e. x: C is real on the positive real axis. -/
lemma deriv_im_ae : ∀ᵐ x ∂(volume : Measure Point), ∀ k,
    (deriv (fun z => Base.baseFlowC z x k) (LC : ℂ)).im = 0 := by
  filter_upwards [holoM_spec] with x hxH k
  set f : ℂ → ℂ := fun z => Base.baseFlowC z x k
  have hda : HasDerivAt f (deriv f (LC : ℂ)) (LC : ℂ) :=
    ((hxH k).1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => (f y).im) (deriv f (LC : ℂ)).im LC :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (x := LC) hda.comp_ofReal)
  have hev : (fun y : ℝ => (f y).im) =ᶠ[𝓝 LC] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds LC_pos'] with y hy
    simp only [f, baseFlowC_ofReal hy.le, Complex.ofReal_im]
  exact h1.unique ((hasDerivAt_const LC (0 : ℝ)).congr_of_eventuallyEq hev)

/-- `baseTransport` as `transOpOf` of the transport field. -/
lemma baseTransport_eq_of (l : ℝ) : baseTransport l = transOpOf (transportField l) :=
  (transOpOf_eq (measurable_transportField l) (transportField_le l)).symm

/-- **convT₁ = H0·𝒯(d)**, d = `dLC`. -/
theorem deriv_baseTransport_eq : deriv baseTransport LC = transOpOf dLC := by
  have hfun : baseTransport = fun s => transOpOf (transportField s) := funext baseTransport_eq_of
  have hD : HasDerivAt (fun s => transOpOf (transportField s)) (transOpOf dLC) LC := by
    refine hasDerivAt_transOpOf transportField dLC measurable_transportField measurable_dLC
      (fun s => ⟨_, transportField_le s⟩) ⟨_, dLC_le⟩ ?_
    intro ε hε
    set K : ℝ := 8 * holoM / 1 ^ 2
    have hK0 : 0 ≤ K := by
      have : 0 ≤ holoM := by
        obtain ⟨x, hx⟩ := holoM_spec.exists
        exact (norm_nonneg _).trans ((hx 0).2 _ (mem_ball_self one_pos))
      positivity
    have hδ : 0 < ε / (K + 1) := by positivity
    filter_upwards [ball_mem_nhds LC (by norm_num : (0 : ℝ) < 1 / 4), ball_mem_nhds LC hδ,
      lt_mem_nhds LC_pos'] with s' hs' hδs hpos
    have hδ' : |s' - LC| < ε / (K + 1) := by rw [mem_ball, Real.dist_eq] at hδs; exact hδs
    refine ae_restrict_of_ae ?_
    filter_upwards [holoM_spec, dLC_ae, baseField_ae_eq s', baseField_ae_eq LC] with x hxH hd hfs' hfs k
    obtain ⟨-, h2⟩ := holo_taylor one_pos (hxH k).1 (hxH k).2 (mem_ball_self (by norm_num))
      (ofReal_mem_ball hs')
    have hn : ‖(s' : ℂ) - (LC : ℂ)‖ = |s' - LC| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hn] at h2
    have e : transportField s' x k - transportField LC x k - (s' - LC) * dLC x k =
        (Base.baseFlowC (s' : ℂ) x k - Base.baseFlowC (LC : ℂ) x k -
          ((s' : ℂ) - (LC : ℂ)) * deriv (fun z => Base.baseFlowC z x k) (LC : ℂ)).re := by
      simp only [transportField, hfs, hfs', hd k, baseFlow_eq_re hpos.le, baseFlow_eq_re LC_pos'.le,
        Complex.sub_re, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
      ring
    rw [e]
    refine ((Complex.abs_re_le_norm _).trans h2).trans ?_
    have ha : 0 ≤ |s' - LC| := abs_nonneg _
    have hb : (K + 1) * |s' - LC| ≤ ε := by
      have := mul_lt_mul_of_pos_left hδ' (by positivity : (0 : ℝ) < K + 1)
      rw [mul_div_cancel₀ _ (by positivity : (K + 1) ≠ 0)] at this
      exact this.le
    calc 8 * holoM / 1 ^ 2 * |s' - LC| ^ 2 = (K * |s' - LC|) * |s' - LC| := by ring
      _ ≤ ((K + 1) * |s' - LC|) * |s' - LC| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ha) ha
      _ ≤ ε * |s' - LC| := mul_le_mul_of_nonneg_right hb ha
  rw [hfun]; exact hD.deriv

/-! ## 𝒯_ℂ of real fields and a.e. congruence -/

lemma transOpCAE_ofReal {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B) :
    transOpCAE (fun x k => (b x k : ℂ)) = transOpOf b := by
  have h1 : (fun x k => ((b x k : ℂ)).re) = b := by funext x k; simp
  have h2 : (fun x k => ((b x k : ℂ)).im) = (0 : Point → Idx → ℝ) := by funext x k; simp
  rw [transOpCAE, h1, h2, transOpAE_zero, smul_zero, add_zero, transOpAE_eq_transOpOf hb hB]

lemma essB_congr_rep {b : Point → Idx → ℝ} (h : EssB b) :
    ∃ (b₀ : Point → Idx → ℝ) (hb₀ : Measurable b₀) (B₀ : ℝ) (hB₀ : ∀ x k, |b₀ x k| ≤ B₀),
      b₀ =ᵐ[dx] b ∧ transOpAE b = VK.transOp (rotKappa 1) b₀ hb₀ B₀ hB₀ := by
  obtain ⟨hm, B, hB⟩ := h
  set b₀ := {x | ∀ k, |b x k| ≤ B}.indicator b
  have hb₀ : Measurable b₀ := hm.indicator (measurableSet_bounded hm B)
  have hB₀ : ∀ x k, |b₀ x k| ≤ max B 0 := fun x k => by
    by_cases hx : x ∈ {x | ∀ k, |b x k| ≤ B}
    · simp only [b₀, Set.indicator_of_mem hx]; exact (hx k).trans (le_max_left _ _)
    · simp only [b₀, Set.indicator_of_notMem hx]; simp
  have he : b₀ =ᵐ[dx] b := by
    filter_upwards [hB] with x hx
    simp only [b₀, Set.indicator_of_mem (show x ∈ {x | ∀ k, |b x k| ≤ B} from hx)]
  exact ⟨b₀, hb₀, _, hB₀, he, transOpAE_eq hm hB hb₀ hB₀ he⟩

lemma transOpAE_congr {b₁ b₂ : Point → Idx → ℝ} (h₁ : EssB b₁) (h₂ : EssB b₂) (h : b₁ =ᵐ[dx] b₂) :
    transOpAE b₁ = transOpAE b₂ := by
  obtain ⟨b₀, hb₀, B₀, hB₀, he, e₁⟩ := essB_congr_rep h₁
  obtain ⟨hm₂, B₂, hB₂⟩ := h₂
  rw [e₁, transOpAE_eq hm₂ hB₂ hb₀ hB₀ (he.trans h)]

lemma transOpCAE_congr {b₁ b₂ : Point → Idx → ℂ} (h₁ : EssBC b₁) (h₂ : EssBC b₂) (h : b₁ =ᵐ[dx] b₂) :
    transOpCAE b₁ = transOpCAE b₂ := by
  have hr : (fun x k => (b₁ x k).re) =ᵐ[dx] (fun x k => (b₂ x k).re) := by
    filter_upwards [h] with x hx; rw [hx]
  have hi : (fun x k => (b₁ x k).im) =ᵐ[dx] (fun x k => (b₂ x k).im) := by
    filter_upwards [h] with x hx; rw [hx]
  rw [transOpCAE, transOpCAE, transOpAE_congr (essB_re h₁) (essB_re h₂) hr,
    transOpAE_congr (essB_im h₁) (essB_im h₂) hi]

/-! ## The identity -/

/-- The measurable field β′_z = C(z) − C(λ_c) − (z − λ_c) d. -/
def betaM (z : ℂ) : Point → Idx → ℂ := fun x k =>
  Base.baseFlowC z x k - Base.baseFlowC (LC : ℂ) x k - (z - LC) * (dLC x k : ℂ)

lemma ae_dx_of_ae {p : Point → Prop} (h : ∀ᵐ x ∂(volume : Measure Point), p x) : ∀ᵐ x ∂dx, p x :=
  ae_restrict_of_ae h

lemma essBC_baseFlowC {z : ℂ} (hz : z ∈ ball (LC : ℂ) 1) : EssBC (Base.baseFlowC z) := by
  refine ⟨measurable_baseFlowC z, holoM, ae_dx_of_ae ?_⟩
  filter_upwards [holoM_spec] with x hx k
  exact (hx k).2 z hz

lemma essBC_ofReal {b : Point → Idx → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x k, |b x k| ≤ B) :
    EssBC (fun x k => (b x k : ℂ)) := by
  refine ⟨?_, B, Eventually.of_forall fun x k => ?_⟩
  · exact measurable_pi_lambda _ fun k => Complex.measurable_ofReal.comp ((measurable_pi_apply k).comp hb)
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact hB x k

lemma betaM_ae (z : ℂ) : betaM z =ᵐ[volume] baseBeta z := by
  filter_upwards [dLC_ae, deriv_im_ae] with x hd hi
  funext k
  have hk : (dLC x k : ℂ) = deriv (fun z => Base.baseFlowC z x k) (LC : ℂ) :=
    Complex.ext (by simp [hd k]) (by simp [hi k])
  simp only [betaM, baseBeta, hk]

/-- The four fields of the identity. -/
def fTl (l : ℝ) : Point → Idx → ℂ := fun x k => (transportField l x k : ℂ)
def fDz (z : ℂ) (l : ℝ) : Point → Idx → ℂ := fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k
def fdC : Point → Idx → ℂ := fun x k => (dLC x k : ℂ)

lemma transOpCAE_fTl (l : ℝ) : transOpCAE (fTl l) = baseTransport l := by
  rw [baseTransport_eq_of]; exact transOpCAE_ofReal (measurable_transportField l) (transportField_le l)

/-- **C = 𝒯_ℂ(β′_z)** on the domain of `BaseRem` (l > 0, l and z in the unit disc about λ_c). -/
theorem baseRem_op {l : ℝ} (hl : 0 < l) (hlb : (l : ℂ) ∈ ball (LC : ℂ) 1) {z : ℂ} (hz : z ∈ ball (LC : ℂ) 1) :
    baseTransport l + transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k) -
        baseTransport LC - ((z - (LC : ℂ)) / (H0 : ℂ)) • Stress.convT₁ = transOpCAE (betaM z) := by
  have hH0 : (H0 : ℂ) ≠ 0 := by norm_num [H0]
  have eTl : EssBC (fTl l) := essBC_ofReal (measurable_transportField l) (transportField_le l)
  have eT0 : EssBC (fTl LC) := essBC_ofReal (measurable_transportField LC) (transportField_le LC)
  have eDz : EssBC (fDz z l) := by
    have := essBC_add (essBC_baseFlowC hz) (essBC_smul (-1) (essBC_baseFlowC hlb))
    convert this using 1; funext x k; simp only [fDz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have edC : EssBC fdC := essBC_ofReal measurable_dLC dLC_le
  have hconv : ((z - (LC : ℂ)) / (H0 : ℂ)) • Stress.convT₁ = (z - LC) • transOpCAE fdC := by
    have hd : transOpCAE fdC = transOpOf dLC := transOpCAE_ofReal measurable_dLC dLC_le
    rw [Stress.convT₁, deriv_baseTransport_eq, ← hd, smul_smul, div_mul_cancel₀ _ hH0]
  have hlhs : baseTransport l + transOpCAE (fun x k => Base.baseFlowC z x k - Base.baseFlowC (l : ℂ) x k) -
        baseTransport LC - ((z - (LC : ℂ)) / (H0 : ℂ)) • Stress.convT₁ =
      transOpCAE (fTl l + fDz z l - fTl LC - (z - LC) • fdC) := by
    rw [hconv, transOpCAE_comb (essBC_add eTl eDz) eT0 edC, transOpCAE_add eTl eDz, transOpCAE_fTl,
      transOpCAE_fTl]
    rfl
  have e1 : EssBC (fTl l + fDz z l - fTl LC - (z - LC) • fdC) := by
    have := essBC_add (essBC_add eTl eDz) (essBC_add (essBC_smul (-1) eT0) (essBC_smul (-(z - LC)) edC))
    convert this using 1; funext x k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : EssBC (betaM z) := by
    have := essBC_add (essBC_add (essBC_baseFlowC hz) (essBC_smul (-1) (essBC_baseFlowC LC_mem_ball)))
      (essBC_smul (-(z - LC)) edC)
    convert this using 1; funext x k; simp only [betaM, fdC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlhs]
  refine transOpCAE_congr e1 e2 (ae_dx_of_ae ?_)
  filter_upwards [baseField_ae_eq l, baseField_ae_eq LC] with x h1 h2
  funext k
  have r1 : Base.baseFlowC (l : ℂ) x k = (baseFlow l x k : ℂ) := by rw [baseFlowC_ofReal hl.le]
  have r2 : Base.baseFlowC ((LC : ℝ) : ℂ) x k = (baseFlow LC x k : ℂ) := by rw [baseFlowC_ofReal LC_pos'.le]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fTl, fDz, fdC, betaM,
    transportField, h1, h2, Complex.ofReal_add, r1, r2]
  ring

end Karman.Wake

#print axioms Karman.Wake.deriv_baseTransport_eq
#print axioms Karman.Wake.baseRem_op
#print axioms Karman.Wake.betaM_ae
#print axioms Karman.Wake.baseExtra_gain
#print axioms Karman.Wake.schwarz2
