import Karman.BaseVariation
import Karman.TrialFields
import Karman.StreamFollow

/-!
# The movement of the concrete pencils is λ_c·𝒯(g′)

With W s = `realW (g s) s` = 𝒯(e₁ + C(s)) + 𝒯(g s) and W_f(l, z) = `frozenWae (g l) l z`
= W(l) + 𝒯_ℂ(C(z) − C(l)), on the real axis the frozen block is the real block with the correction held at the
centre (`frozenWae_ofReal`, from `baseFlowC_ofReal` and additivity of 𝒯). Hence the real pencil is the frozen
pencil plus λ_c(𝒯(g s) − 𝒯(g l)) near l, and `movement` (real derivative minus complex derivative at z = l) is
λ_c times the derivative of s ↦ 𝒯(g s) (`movement_concrete`). No hypothesis on the base flow is needed beyond
the complex differentiability of W_f(l, ·) at l, which `variation` asserts.
-/

namespace Karman.Wake
open MeasureTheory Filter
open scoped Topology

/-- On the real axis the frozen block is the real block with the correction held at the centre. -/
theorem frozenWae_ofReal (g : Point → Idx → ℝ) {l s : ℝ} (hl : 0 ≤ l) (hs : 0 ≤ s) :
    frozenWae g l (s : ℂ) = realW g s := by
  have hre : (fun x k => (Base.baseFlowC (s : ℂ) x k - Base.baseFlowC (l : ℂ) x k).re) =
      fun x k => baseFlow s x k - baseFlow l x k := by
    funext x k; rw [baseFlowC_ofReal hs, baseFlowC_ofReal hl]; simp
  have him : (fun x k => (Base.baseFlowC (s : ℂ) x k - Base.baseFlowC (l : ℂ) x k).im) =
      (0 : Point → Idx → ℝ) := by
    funext x k; rw [baseFlowC_ofReal hs, baseFlowC_ofReal hl]; simp
  set d : Point → Idx → ℝ := fun x k => baseField s x k - baseField l x k with hd
  have hdm : Measurable d := measurable_pi_lambda _ fun k =>
    ((measurable_pi_apply k).comp (measurable_baseField s)).sub
      ((measurable_pi_apply k).comp (measurable_baseField l))
  have hdB : ∀ x k, |d x k| ≤ baseBound s + baseBound l := fun x k =>
    (abs_sub _ _).trans (add_le_add (baseField_le s x k) (baseField_le l x k))
  have hmeas : Measurable (fun x k => baseFlow s x k - baseFlow l x k) := by
    rw [← hre]
    exact measurable_pi_lambda _ fun k => Complex.measurable_re.comp
      (((measurable_pi_apply k).comp (measurable_baseFlowC _)).sub
        ((measurable_pi_apply k).comp (measurable_baseFlowC _)))
  have hae : d =ᵐ[dx] (fun x k => baseFlow s x k - baseFlow l x k) := by
    have h1 := ae_restrict_of_ae (μ := volume) (s := Ω) (baseField_ae_eq s)
    have h2 := ae_restrict_of_ae (μ := volume) (s := Ω) (baseField_ae_eq l)
    filter_upwards [h1, h2] with x hx1 hx2
    funext k
    simp only [hd, hx1, hx2]
  have haeB : ∀ᵐ x ∂dx, ∀ k, |(fun x k => baseFlow s x k - baseFlow l x k) x k| ≤
      baseBound s + baseBound l := by
    filter_upwards [hae] with x hx k
    have e : d x k = baseFlow s x k - baseFlow l x k := congrFun hx k
    show |baseFlow s x k - baseFlow l x k| ≤ _
    rw [← e]; exact hdB x k
  have hT : transOpAE (fun x k => baseFlow s x k - baseFlow l x k) = transOpOf d := by
    rw [transOpAE_eq hmeas haeB hdm hdB hae, ← transOpOf_eq hdm hdB]
  have hsum : transportField s = transportField l + d := by
    funext x k; simp only [transportField, hd, Pi.add_apply]; ring
  have hbt : ∀ t, baseTransport t = transOpOf (transportField t) := fun t => by
    rw [baseTransport, transOpOf_eq (measurable_transportField t) (transportField_le t)]
  unfold frozenWae realW
  rw [transOpCAE, hre, him, transOpAE_zero, smul_zero, add_zero, hT, hbt s, hbt l, hsum,
    transOpOf_add (measurable_transportField l) hdm (transportField_le l) hdB]
  abel

/-- **The movement of the concrete pencils.** If s ↦ 𝒯(g s) has derivative T′ at l > 0 (real) and
W_f(l, ·) is complex differentiable at l, then `movement realP frozenP l = λ_c • T′`. -/
theorem movement_concrete (TA : TrialData.TrialArchive) (g : ℝ → Point → Idx → ℝ) {l : ℝ} (hl : 0 < l)
    {T' : VK.E₁ →L[ℂ] VK.E₁} (hg : HasDerivAt (fun s => transOpOf (g s)) T' l)
    (hWf : DifferentiableAt ℂ (fun z => frozenWae (g l) l z) (l : ℂ)) :
    movement (trialPencil TA (fun s => realW (g s) s))
      (trialFrozen TA (fun l z => frozenWae (g l) l z)) l = (LC : ℂ) • T' := by
  set F : ℂ → VK.E₁ →L[ℂ] VK.E₁ := fun z => VK.pencilL z (frozenWae (g l) l z) with hF
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hFd : DifferentiableAt ℂ F (l : ℂ) := by
    have hq : DifferentiableAt ℂ (fun z : ℂ => (LC : ℂ) / z) (l : ℂ) :=
      (differentiableAt_const (LC : ℂ)).div differentiableAt_id hl0
    have h1 : DifferentiableAt ℂ (fun z : ℂ => ((LC : ℂ) / z) • VK.gradOp (rotKappa 1)) (l : ℂ) :=
      hq.smul_const (VK.gradOp (rotKappa 1))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (NU + SLOPE * (z - LC)) • VK.massOp (rotKappa 1)) (l : ℂ) :=
      ((differentiableAt_const _).add ((differentiableAt_const _).mul
        (differentiableAt_id.sub (differentiableAt_const _)))).smul_const _
    exact (h1.add h2).add (hWf.const_smul (LC : ℂ))
  have hFr : HasDerivAt (fun s : ℝ => F (s : ℂ)) (deriv F (l : ℂ)) l := by
    have hF2 : HasDerivAt F (deriv F (l : ℂ)) (Complex.ofRealCLM l) := by
      rw [Complex.ofRealCLM_apply]; exact hFd.hasDerivAt
    have h := HasDerivAt.scomp l hF2 Complex.ofRealCLM.hasDerivAt
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
  have heq : (fun s => (trialPencil TA (fun s => realW (g s) s) s).L) =ᶠ[𝓝 l]
      fun s => F (s : ℂ) + (LC : ℂ) • (transOpOf (g s) - transOpOf (g l)) := by
    filter_upwards [lt_mem_nhds hl] with s hs
    change VK.pencilL (s : ℂ) (realW (g s) s) = VK.pencilL (s : ℂ) (frozenWae (g l) l s) + _
    rw [frozenWae_ofReal (g l) hl.le hs.le]
    unfold VK.pencilL realW
    rw [smul_sub, smul_add, smul_add]
    abel
  have hR : HasDerivAt (fun s => (trialPencil TA (fun s => realW (g s) s) s).L)
      (deriv F (l : ℂ) + (LC : ℂ) • T') l := by
    have h := hFr.add ((hg.sub_const (transOpOf (g l))).const_smul (LC : ℂ))
    exact h.congr_of_eventuallyEq heq
  unfold movement
  rw [hR.deriv]
  change deriv F (l : ℂ) + (LC : ℂ) • T' - deriv F (l : ℂ) = _
  abel

#print axioms frozenWae_ofReal
#print axioms movement_concrete

end Karman.Wake
