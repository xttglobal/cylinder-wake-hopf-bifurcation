import Karman.TransportC1
import Karman.BaseComplex
import Karman.BaseVariation

/-! # `variation`'s C¹ clause for the paper's real transport block

W l = `realW (g l) l` = baseTransport l + 𝒯(g l) (`BaseComplex`). By `contDiffAt_transOp` the clause
`ContDiffAt ℝ 1 W l` of `cylinder_wake_concrete_blocks`' `variation` follows from two statements about fields:
C¹ of the base transport (base-bound-spec Part 2) and ess-sup C¹ in the parameter of the steady correction g
(`realW_contDiffAt`). The second is an output the steady groups must supply.
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Filter
open scoped Topology

/-- C¹ of s ↦ 𝒯(g s) (`transOpOf`) from ess-sup C¹ of the field g on a neighbourhood of l. -/
theorem contDiffAt_transOpOf (g g' : ℝ → Point → Idx → ℝ) (hg : ∀ s, Measurable (g s))
    (hg' : ∀ s, Measurable (g' s)) (hB : ∀ s, ∃ B, ∀ x k, |g s x k| ≤ B)
    (hB' : ∀ s, ∃ B, ∀ x k, |g' s x k| ≤ B) {l : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 l)
    (hderiv : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
      |g s' x k - g s x k - (s' - s) * g' s x k| ≤ ε * |s' - s|)
    (hcont : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |g' s' x k - g' s x k| ≤ ε) :
    ContDiffAt ℝ 1 (fun s => transOpOf (g s)) l := by
  have e : (fun s => transOpOf (g s)) = fun s => VK.transOp (rotKappa 1) (g s) (hg s)
      (hB s).choose (hB s).choose_spec := funext fun s => transOpOf_eq (hg s) (hB s).choose_spec
  rw [e]
  exact VK.contDiffAt_transOp (rotKappa 1) g g' hg hg' (fun s => (hB s).choose) (fun s => (hB' s).choose)
    (fun s => (hB s).choose_spec) (fun s => (hB' s).choose_spec) hu hderiv hcont

/-- **`variation`'s C¹ clause for W l = realW (g l) l**, from C¹ of the base transport at l and ess-sup C¹ of
the correction g near l. -/
theorem realW_contDiffAt (g g' : ℝ → Point → Idx → ℝ) (hg : ∀ s, Measurable (g s))
    (hg' : ∀ s, Measurable (g' s)) (hB : ∀ s, ∃ B, ∀ x k, |g s x k| ≤ B)
    (hB' : ∀ s, ∃ B, ∀ x k, |g' s x k| ≤ B) {l : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 l)
    (hderiv : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
      |g s' x k - g s x k - (s' - s) * g' s x k| ≤ ε * |s' - s|)
    (hcont : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |g' s' x k - g' s x k| ≤ ε)
    (hbase : ContDiffAt ℝ 1 baseTransport l) :
    ContDiffAt ℝ 1 (fun s => realW (g s) s) l := by
  have h := contDiffAt_transOpOf g g' hg hg' hB hB' hu hderiv hcont
  exact hbase.add h

/-- **`variation`'s C¹ clause from two field statements**: the base's complex continuation is holomorphic and
uniformly bounded on a disc about l (`BaseHolo`), and the correction g is ess-sup C¹ near l. -/
theorem realW_contDiffAt_of_holo (g g' : ℝ → Point → Idx → ℝ) (hg : ∀ s, Measurable (g s))
    (hg' : ∀ s, Measurable (g' s)) (hB : ∀ s, ∃ B, ∀ x k, |g s x k| ≤ B)
    (hB' : ∀ s, ∃ B, ∀ x k, |g' s x k| ≤ B) {l : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 l)
    (hderiv : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k,
      |g s' x k - g s x k - (s' - s) * g' s x k| ≤ ε * |s' - s|)
    (hcont : ∀ s ∈ u, ∀ ε > 0, ∀ᶠ s' in 𝓝 s, ∀ᵐ x ∂dx, ∀ k, |g' s' x k - g' s x k| ≤ ε)
    {R M : ℝ} (hR : 0 < R) (hRl : R ≤ l) (hH : BaseHolo l R M) :
    ContDiffAt ℝ 1 (fun s => realW (g s) s) l :=
  realW_contDiffAt g g' hg hg' hB hB' hu hderiv hcont (contDiffAt_baseTransport hR hRl hH)

end Karman.Wake

#print axioms Karman.Wake.contDiffAt_transOpOf
#print axioms Karman.Wake.realW_contDiffAt
#print axioms Karman.Wake.realW_contDiffAt_of_holo
