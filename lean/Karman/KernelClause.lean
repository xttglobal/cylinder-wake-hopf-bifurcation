import Karman.KernelWeak
import Karman.InteriorDense
import Karman.ZDensity8

/-! # The kernel clause of `low` (and the identity behind `hc` of blocks)

For a solution v of the shifted equation at z (`Shifted l u z v 0`), with u the steady velocity (weak derivatives,
divergence free, its wake correction with a Lipschitz representative), the pencil 𝒦 + z𝒩 + l(𝒯(e₁ + C_l) + 𝒯(g)) of
V_κ annihilates `jetV κ (reflectJet v)`, and that vector vanishes only if v.u does.

* `pencil_inner_interior` (KernelWeak.lean): the pencil's value is orthogonal to every interior trial field;
* `eq_zero_of_inner_interior` (InteriorDense.lean): interior trial fields are dense in V_κ;
* `h1Approx_of_Z` (ZDensity8.lean), `h1Approx_reflectJet`, `u_ae_zero_of_jetV`, `ae_zero_of_reflectJet`.

`ukz_kernel` is the clause for the frequency-k operator `Freq.UKz` = (λ_c/l)·pencil at z = k·z_l, and
`hker_of_branch` the form Main's `low` needs, from `SteadyBranch` and the correction's `SteadyCmp`.
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Set VK Freq KW

/-- **The pencil annihilates the reflected solution.** -/
theorem pencil_kernel (κ : ℝ) [Fact (0 < κ)] {l : ℝ} {u : Jet ℝ} {z : ℂ} {v : Jet ℂ} {φ : Point → Idx → ℝ}
    (hv : Shifted l u z v 0) (hu : Derivatives u) (hsol : Solenoidal u)
    (hs : SteadyCmp (correction l u) φ) :
    (gradOp κ + z • massOp κ + (l : ℂ) • (baseTransportK κ l + transOpOfK κ (correction l u)))
        (jetV κ (reflectJet v)) = 0 ∧
      (jetV κ (reflectJet v) = 0 → v.u =ᵐ[dx] 0) :=
  ⟨eq_zero_of_inner_interior κ _ (fun ψ hψ => pencil_inner_interior κ hv hu hsol hs ψ hψ),
   fun h => ae_zero_of_reflectJet
     (u_ae_zero_of_jetV κ (h1Approx_reflectJet (ZDens.h1Approx_of_Z hv.1)) h)⟩

/-- `UKz z gs k l` is λ_c/l times the pencil at k·z_l. -/
lemma ukz_eq_smul (z : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) (k : ℕ) {l : ℝ} (hl : l ≠ 0) (x : HSK k) :
    UKz z gs k l x = ((LC / l : ℝ) : ℂ) •
      (gradOp (kapK k) + ((k : ℂ) * z l) • massOp (kapK k) +
        (l : ℂ) • (baseTransportK (kapK k) l + transOpOfK (kapK k) (gs l))) x := by
  have hc : (LC : ℂ) = ((LC / l : ℝ) : ℂ) * (l : ℂ) := by
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
    push_cast
    rw [div_mul_cancel₀ _ hl']
  simp only [UKz, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hc, smul_add, mul_smul]

/-- **The kernel clause for the frequency-k operator.** -/
theorem ukz_kernel (z : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) {k : ℕ} {l : ℝ} (hl : l ≠ 0) {u : Jet ℝ}
    {v : Jet ℂ} {φ : Point → Idx → ℝ} (hgs : gs l = correction l u)
    (hv : Shifted l u (k * z l) v 0) (hu : Derivatives u) (hsol : Solenoidal u)
    (hs : SteadyCmp (correction l u) φ) :
    ∃ x, UKz z gs k l x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0) := by
  obtain ⟨h0, h1⟩ := pencil_kernel (kapK k) hv hu hsol hs
  refine ⟨jetV (kapK k) (reflectJet v), ?_, h1⟩
  rw [ukz_eq_smul z gs k hl, hgs, h0, smul_zero]

/-- **The kernel clause in the form of Main's `low`**, from the steady branch. -/
theorem hker_of_branch {b : ℝ → Flow} (hB : SteadyBranch b) (z : ℝ → ℂ)
    (hs : ∀ l ∈ Ioo (23.4639607 : ℝ) 23.4639762, ∃ φ, SteadyCmp (correction l (b l).vel) φ) :
    ∀ l ∈ Ioo (23.4639607 : ℝ) 23.4639762, (z l).re = 0 → ∀ k : ℕ, 2 ≤ k → k < 12 →
      ∀ v, Shifted l (b l).vel (k * z l) v 0 →
        ∃ x, UKz z (fun s => correction s (b s).vel) k l x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0) := by
  intro l hl _ k _ _ v hv
  have hlI : l ∈ I := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hst := ((hB l hlI).2.2 1.1 (by norm_num [admissible])).2.1.self_of_nhds
  obtain ⟨φ, hφ⟩ := hs l hl
  exact ukz_kernel z _ (by linarith [hl.1]) rfl hv hst.1.1 hst.2.2.1 hφ

end Karman.Wake

#print axioms Karman.Wake.pencil_kernel
#print axioms Karman.Wake.ukz_kernel
#print axioms Karman.Wake.hker_of_branch
