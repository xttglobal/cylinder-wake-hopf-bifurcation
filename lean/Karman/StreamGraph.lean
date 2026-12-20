import Karman.GraphRescale
import Karman.StreamPencil

/-! Transfer the physical kernel and Jordan equations to the affine stream pencil. -/

namespace Karman.Wake

/-- The lifting and graph identities for the physical equation give the three
graph relations used by the simple-mode criterion for the stream pencil. -/
theorem stream_graph {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : StreamPencil E) (K N W : E →L[ℂ] E) (l : ℝ) (hl : 0 < l) (t : ℂ)
    (hL : A.L = ((LC : ℂ) / l) • K + (NU + SLOPE * ((l : ℂ) - LC)) • N + (LC : ℂ) • W)
    (hM : A.M = (T0 : ℂ) • N)
    (u : Jet ℝ) (V : Jet ℂ → E)
    (hs : ∀ x, K x + pencilValue l t • N x + (l : ℂ) • W x = 0 →
      ∃ v, Shifted l u (pencilValue l t) v 0 ∧ V v = x)
    (hg : ∀ v w, Z w → Shifted l u (pencilValue l t) v w.u →
      K (V v) + pencilValue l t • N (V v) + (l : ℂ) • W (V v) = -N (V w))
    (hzero : ∃ v, Z v ∧ v.u = 0 ∧ V v = 0) :
    (∀ x, A.op t x = 0 → ∃ v, Shifted l u (pencilValue l t) v 0 ∧ V v = x) ∧
    (∀ v, Shifted l u (pencilValue l t) v 0 → A.op t (V v) = 0) ∧
    (∀ v w, Shifted l u (pencilValue l t) v 0 → Shifted l u (pencilValue l t) w v.u →
      ∃ a : ℂ, a ≠ 0 ∧ A.op t (V w) = a • A.M (V v)) := by
  have hop : A.op t = ((LC : ℂ) / l) • K +
      (NU + SLOPE * ((l : ℂ) - LC) + T0 * t) • N + (LC : ℂ) • W := by
    rw [StreamPencil.op, hL, hM]
    module
  rw [hop, hM]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hs x ((graph_homogeneous K N W l hl t x).mp hx)
  · intro v hv
    obtain ⟨z, hz, hzu, hzV⟩ := hzero
    apply (graph_homogeneous K N W l hl t (V v)).mpr
    simpa only [hzV, map_zero, neg_zero] using hg v z hz (by rwa [hzu])
  · intro v w hv hw
    exact graph_rescale K N W l hl t (V v) (V w) (hg w v hv.1 hw)

#print axioms stream_graph

end Karman.Wake
