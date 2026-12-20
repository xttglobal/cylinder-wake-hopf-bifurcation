import Karman.Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

-- Support arguments adapted from ../quintic/inputs/openai-math/lean/OAI/Geometry/Riemannian/HarmonicCore/Sobolev.lean.
namespace Karman.Wake

theorem test_add_real {a b : Field ℝ} (ha : Test a) (hb : Test b) : Test (a + b) := by
  refine ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
    (tsupport_add a b).trans (Set.union_subset ha.2.2.1 hb.2.2.1), ?_⟩
  intro x
  unfold partialD
  rw [fderiv_add (ha.1.differentiable (by simp) x) (hb.1.differentiable (by simp) x)]
  change (partialD 0 a x 0 + partialD 0 b x 0) + (partialD 1 a x 1 + partialD 1 b x 1) = 0
  rw [add_add_add_comm, ha.2.2.2 x, hb.2.2.2 x, add_zero]

theorem test_smul_real (r : ℝ) {a : Field ℝ} (ha : Test a) : Test (r • a) := by
  refine ⟨ha.1.const_smul r, ha.2.1.smul_left (f := fun _ : Point => r),
    (tsupport_smul_subset_right (fun _ : Point => r) a).trans ha.2.2.1, ?_⟩
  intro x
  unfold partialD
  rw [fderiv_const_smul (ha.1.differentiable (by simp) x) r]
  change r • partialD 0 a x 0 + r • partialD 1 a x 1 = 0
  rw [← smul_add, ha.2.2.2 x, smul_zero]

#print axioms test_add_real
#print axioms test_smul_real

end Karman.Wake
