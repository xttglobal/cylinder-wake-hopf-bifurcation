import Karman.SteadyDelta
import Karman.SteadyLimit
import Karman.SteadySeq
import Karman.SteadyCompact
import Mathlib.Analysis.Convex.Basic

/-! # Continuity from the single inverse and the midpoint equation -/

namespace Karman.Wake
open Filter
open scoped Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differential of the projected quadratic equation at background x. -/
noncomputable def steadyT (L M : E →L[ℝ] F) (N : E →L[ℝ] E →L[ℝ] F) (l : ℝ) (x : E) :
    E →L[ℝ] F := L + l • (M + N.flip x + N x)

theorem steadyT_apply (L M : E →L[ℝ] F) (N : E →L[ℝ] E →L[ℝ] F) (l : ℝ) (x z : E) :
    steadyT L M N l x z = L z + l • (M z + N z x + N x z) := rfl

/-- A convergent subsequence of quadratic products determines a cluster
point in the strong norm by one inverse. The midpoint inverse then
identifies every such cluster point with the selected solution. -/
theorem steady_continuity [CompleteSpace E] [CompleteSpace F]
    (L M : E →L[ℝ] F) (N : E →L[ℝ] E →L[ℝ] F) (c d : F) (a : ℝ → E) (l : ℝ)
    (B : Set E) (hc : IsClosed B) (hv : Convex ℝ B) (ha : ∀ᶠ t in 𝓝 l, a t ∈ B)
    (hb : ∀ z ∈ B, Function.Bijective (steadyT L M N l z))
    (h : ∀ᶠ s in 𝓝 l, c + L (a s) + s • (d + M (a s) + N (a s) (a s)) = 0)
    (hr : ∃ C : ℝ, ∀ᶠ s in 𝓝 l, ‖d + M (a s) + N (a s) (a s)‖ ≤ C)
    (hk : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 l) →
      ∃ (v : ℕ → ℕ) (y : F), StrictMono v ∧
        Tendsto (fun n => N (a (u (v n)) - a l) (a (u (v n)) - a l)) atTop (𝓝 y)) :
    ContinuousAt a l := by
  have h0 := h.self_of_nhds
  have hB := ha.self_of_nhds
  apply steady_seq _ (hb _ hB) a l
  · refine steady_compact _ a l _ (fun s => N (a s - a l) (a s - a l)) hr hk ?_
    filter_upwards [h] with s hs
    exact steady_delta _ L M N c d (a l) (a s) l s h0 hs (steadyT_apply L M N l (a l))
  intro u x hu hx
  have hxB := hc.mem_of_tendsto hx (hu.eventually ha)
  have hm : (2 : ℝ)⁻¹ • (a l + x) ∈ B := by
    rw [smul_add]
    exact hv hB hxB (by norm_num) (by norm_num) (by norm_num)
  have hlim := steady_limit L M N c d a l h u x hu hx
  have hz := steady_mid _ L M N c d (a l) x l h0 hlim (steadyT_apply L M N l _)
  exact sub_eq_zero.mp ((hb _ hm).1 (hz.trans (map_zero _).symm))

#print axioms steadyT_apply
#print axioms steady_continuity

end Karman.Wake
