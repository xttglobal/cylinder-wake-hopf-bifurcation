import Karman.HForce

/-! The zero-mean solenoidal subspace in spacetime L². -/
noncomputable section
namespace Karman.Wake
open MeasureTheory

def hTarget : Submodule ℝ EnergySpace where
  carrier := {v | ∃ f, Exterior.Htime Ω f ∧ ⇑v =ᵐ[spacetime] fun y => WithLp.toLp 2 (joint f y)}
  zero_mem' := ⟨0,hforce_zero,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro v w ⟨f,hf,hv⟩ ⟨g,hg,hw⟩
    refine ⟨f+g,hforce_add hf hg,?_⟩
    filter_upwards [Lp.coeFn_add v w,hv,hw] with y ha hb hc
    rw [ha,Pi.add_apply,hb,hc]
    rfl
  smul_mem' := by
    rintro r v ⟨f,hf,hv⟩
    refine ⟨r • f,hforce_smul r hf,?_⟩
    filter_upwards [Lp.coeFn_smul r v,hv] with y ha hb
    rw [ha,Pi.smul_apply,hb]
    rfl

theorem htarget_onto (f : ℝ → Field ℝ) (hf : Exterior.Htime Ω f) :
    ∃ v : hTarget, ⇑(v.val) =ᵐ[spacetime] fun y => WithLp.toLp 2 (joint f y) := by
  have h : MemLp (fun y => WithLp.toLp 2 (joint f y) :
      ℝ × Point → EuclideanSpace ℝ (Fin 2)) 2 spacetime :=
    memLp_piLp_iff.mpr (memLp_pi_iff.mp hf.2.1)
  exact ⟨⟨h.toLp _, f, hf, h.coeFn_toLp⟩, h.coeFn_toLp⟩

#print axioms hTarget
#print axioms htarget_onto
end Karman.Wake
