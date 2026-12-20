import Mathlib.Analysis.Normed.Module.Basic

/-! Reflection symmetry of the local solution branch in §2. -/

open Filter
open scoped Topology

namespace Karman.Wake

/-- Local uniqueness identifies the reflected branch, so every invariant
observable is even near the base point. -/
theorem implicit_parity {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : ℝ → X → Y) (G : ℝ → X) (R : X → X) (p : X → ℝ)
    (hG : ContinuousAt G 0) (hR : ContinuousAt R (G 0)) (hf : R (G 0) = G 0)
    (hp : ∀ x, p (R x) = p x)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), F t (G t) = 0)
    (he : ∀ᶠ z in 𝓝 ((0 : ℝ), G 0), F z.1 z.2 = 0 → F (-z.1) (R z.2) = 0)
    (hu : ∀ᶠ z in 𝓝 ((0 : ℝ), G 0), F z.1 z.2 = 0 → z.2 = G z.1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p (G (-t)) = p (G t) := by
  have hid := tendsto_id (x := 𝓝 (0 : ℝ))
  have hpath := hid.prodMk_nhds hG.tendsto
  have href : Tendsto (fun t : ℝ => (-t, R (G t))) (𝓝 0) (𝓝 (0, G 0)) := by
    simpa only [id_eq, neg_zero, Function.comp_apply, hf] using
      hid.neg.prodMk_nhds (hR.tendsto.comp hG.tendsto)
  filter_upwards [hs, hpath.eventually he, href.eventually hu] with t ht het hut
  exact (congrArg p (hut (het ht)).symm).trans (hp (G t))

#print axioms implicit_parity

end Karman.Wake
