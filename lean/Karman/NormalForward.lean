import Karman.NormalAnalytic
import Karman.PhysicalEnergy

/-! Passing from a normalized solution branch to periodic wakes. -/

namespace Karman.Wake
open Filter
open scoped Topology

/-- Positive amplitudes give nonzero physical waves near the bifurcation point.
The local lifting property therefore applies to the rescaled equation. -/
theorem normal_forward {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ → X →L[ℝ] F) (B : X →L[ℝ] F)
    (N : X →L[ℝ] X →L[ℝ] F) (rep : X → Oscillation) (b : ℝ → Flow) (q l w : ℝ)
    (L W : ℝ → ℝ) (Q : ℝ → X) (hL : ContinuousAt L 0) (hW : ContinuousAt W 0)
    (hQ : ContinuousAt Q 0) (hl : L 0 = l) (hw : W 0 = w)
    (eq : ∀ᶠ x in 𝓝 (0 : ℝ), T (L x) (Q x) + (W x - w) • B (Q x) +
      (x * L x) • N (Q x) (Q x) = 0)
    (M : X →L[ℝ] EnergySpace) (hm : M (Q 0) ≠ 0)
    (lift : ∀ᶠ y in 𝓝 (l, w, (0 : X)), M y.2.2 ≠ 0 →
      T y.1 y.2.2 + (y.2.1 - w) • B y.2.2 + y.1 • N y.2.2 y.2.2 = 0 →
      Periodic q y.1 y.2.1 (b y.1).vel (rep y.2.2)) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), Periodic q (L x) (W x) (b (L x)).vel (rep (x • Q x)) := by
  have hP : ContinuousAt (fun x : ℝ => x • Q x) 0 := continuousAt_id.smul hQ
  have hpath : Tendsto (fun x : ℝ => (L x, W x, x • Q x)) (𝓝 0) (𝓝 (l, w, (0 : X))) := by
    simpa only [hl, hw, zero_smul] using
      (hL.prodMk (hW.prodMk hP)).tendsto
  have hM : ∀ᶠ x in 𝓝 (0 : ℝ), M (Q x) ≠ 0 :=
    (M.continuous.continuousAt.comp' hQ).eventually_ne hm
  filter_upwards [self_mem_nhdsWithin, eq.filter_mono nhdsWithin_le_nhds,
    hM.filter_mono nhdsWithin_le_nhds, (hpath.eventually lift).filter_mono nhdsWithin_le_nhds]
    with x hx he hn h
  have hx' : x ≠ 0 := (show 0 < x from hx).ne'
  refine h ?_ ((normal_scale T B N (Q x) x (L x) w (W x) hx').mpr he)
  change M (x • Q x) ≠ 0
  rw [map_smul]
  exact smul_ne_zero hx' hn

#print axioms normal_forward

end Karman.Wake
