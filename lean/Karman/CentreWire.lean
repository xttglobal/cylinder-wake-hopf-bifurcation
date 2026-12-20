import Karman.CentreSplit
import Karman.RemAssembly

/-! # The binder `bandCore'` from the centre statement

`bandCore'` of `cylinder_wake_rem10` asks for `bandCore` of the real trial pencil eventually near every l ∈ J and of
the frozen trial pencil on a neighbourhood of every closed disc |z − l| ≤ .014. Here it follows from

* `SteadyField` (the steady correction's clauses, already derived in `_rem10` as `HSt`),
* `BaseChangeCertified` (`CentreSplit.lean`; ledger S4 with the written exterior estimate),
* the trial clauses `trialCl` (U 0, Z 0 nonzero and their mass weights; rows J1–J2), which speak only of the trial
  fields, on the same neighbourhoods,
* `centreCore centreB`: one statement about the fixed centre operator.

The neighbourhoods: λ ∈ (23.4607, 23.4672) for the real pencil (|λ − λ_c| < .0045), and for the frozen pencil the
open ball |z − l| < .0141, which contains the closed disc of radius .014.
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology

/-- The trial clauses of `bandCore`: they involve the trial fields only. -/
def trialCl (A : StreamPencil VK.E₁) : Prop :=
  A.U 0 ≠ 0 ∧ A.Z 0 ≠ 0 ∧ ‖VK.ι (rotKappa 1) (A.U 0)‖ ≤ chainWeightU ∧
    ‖VK.ι (rotKappa 1) (A.Z 0)‖ ≤ chainWeightZ

lemma steadyCmp_of_field {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    {o : Near × Outer} {F : ℝ → Near × Outer → Near × Outer}
    {raw : ℝ → Near × Outer → Flow} {outside : ℝ → Flow} (hF : SteadyField o F raw outside)
    {l : ℝ} (hl : l ∈ Ioo (23.4607 : ℝ) 23.4672) :
    ∃ φ, SteadyCmp (correction l (wakeFlow o F raw outside l).vel) φ := by
  obtain ⟨hgm, hgB, φ, hφm, hφB, hK, h1, hφg, he, -, hout⟩ := hF l hl
  exact ⟨φ, ⟨hgm, hgB, hφm, hφB, hK, h1, hφg, he.trans (by norm_num), hout⟩⟩

lemma J_sub_steady {l : ℝ} (hl : l ∈ J) : l ∈ Ioo (23.4607 : ℝ) 23.4672 := by
  simp only [J, mem_Icc] at hl
  exact ⟨by linarith [hl.1], by linarith [hl.2]⟩

lemma abs_sub_LC_of {x : ℝ} (hx : x ∈ Ioo (23.4607 : ℝ) 23.4672) : |x - LC| ≤ 0.005 := by
  obtain ⟨h1, h2⟩ := LC_gt
  have hLC : LC = (6604810328515543 / 281474976710656 : ℚ) := rfl
  have e1 : (23.4607 : ℝ) + 0.005 ≥ LC := by rw [hLC]; norm_num
  have e2 : LC ≥ (23.4672 : ℝ) - 0.005 := by rw [hLC]; norm_num
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

/-- **`bandCore'` from the centre.** -/
theorem bandCore'_of_centre {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (TA : TrialData.TrialArchive) (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (Wf : ℝ → ℂ → VK.E₁ →L[ℂ] VK.E₁)
    (hW : W = fun l => realW (correction l (wakeFlow o F raw outside l).vel) l)
    (hWf' : Wf = fun l z => frozenWae (correction l (wakeFlow o F raw outside l).vel) l z)
    (hF : SteadyField o F raw outside) (hP : BaseChangeCertified)
    (hTrial : (∀ l ∈ J, ∀ᶠ x in 𝓝 l, trialCl (trialPencil TA W x)) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014), trialCl (trialFrozen TA Wf l z)))
    (hC : centreCore (St := St) centreB) :
    (∀ l ∈ J, ∀ᶠ x in 𝓝 l, bandCore (St := St) (trialPencil TA W x)) ∧
      (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014), bandCore (St := St) (trialFrozen TA Wf l z)) := by
  constructor
  · intro l hl
    have hO : Ioo (23.4607 : ℝ) 23.4672 ∈ 𝓝 l := Ioo_mem_nhds (J_sub_steady hl).1 (J_sub_steady hl).2
    filter_upwards [hTrial.1 l hl, hO] with x hx hxs
    obtain ⟨φ, hs⟩ := steadyCmp_of_field hF hxs
    obtain ⟨hU, hZ, hwU, hwZ⟩ := hx
    refine bandCore_of_centre _ centreB hU hZ hwU hwZ ?_ hC
    exact centreSplit_real TA W ((abs_sub_LC_of hxs).trans (by norm_num)) (by rw [hW]) hs hP
  · intro l hl
    have hO : ball (l:ℂ) 0.0141 ∈ 𝓝ˢ (closedBall (l:ℂ) 0.014) :=
      isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (by norm_num))
    filter_upwards [hTrial.2 l hl, hO] with z hz hzb
    obtain ⟨φ, hs⟩ := steadyCmp_of_field hF (J_sub_steady hl)
    obtain ⟨hU, hZ, hwU, hwZ⟩ := hz
    refine bandCore_of_centre _ centreB hU hZ hwU hwZ ?_ hC
    have hzl : ‖z - l‖ ≤ 0.0141 := by rw [← dist_eq_norm]; exact (mem_ball.1 hzb).le
    exact centreSplit_frozen TA Wf (abs_sub_LC_of (J_sub_steady hl)) hzl (by rw [hWf']) hs hP

#print axioms bandCore'_of_centre

end Karman.Wake
