import Karman.SteadyContinuity
import Karman.SteadyFinite
import Karman.SteadyRestrict
import Karman.SteadyBound
import Karman.SteadyProject
import Karman.PressureAnalytic
import Karman.TestSteady
import Karman.AnalyticCoord
import Karman.SteadyBij
import Karman.SteadyResidual
import Karman.BinderType

namespace Karman.Wake
open Set Filter MeasureTheory
open scoped Topology

/-- From weak testing, local compactness and the forced inverses to a steady branch in
the Galdi norms, with trivial kernel and continuity uniform outside the disc of radius two. -/
theorem steady_chart {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    [TopologicalSpace W] (b : ℝ → Flow) (q l : ℝ)
    (a : ℝ → E) (c d : F) (L M : E →L[ℝ] F) (N : E →L[ℝ] E →L[ℝ] F)
    (B : Set E) (P : Field ℝ → F)
    (data : IsClosed B ∧ Convex ℝ B ∧ (∀ᶠ t in 𝓝 l, a t ∈ B) ∧
      (∃ C : ℝ, ∀ᶠ t in 𝓝 l, ‖a t‖ ≤ C) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (G : Set W) (R : E → W) (D : W → F),
        IsCompact G ∧ ContinuousOn D G ∧
        ∀ᶠ t in 𝓝 l, R (a t - a l) ∈ G ∧
          ‖N (a t - a l) (a t - a l) - D (R (a t - a l))‖ < ε) ∧
      (∀ f, ∀ p : Pressure ℝ, D1 q p → f =ᵐ[dx] p.grad → P f = 0) ∧
      (∀ v, X₀ q v → ∃ x, steadyT L M N l (a l) x = P (lin l (b l).vel v) ∧
        (x = 0 → v.u =ᵐ[dx] 0)) ∧
      (∃ C : ℝ, ∀ᶠ t in 𝓝 l, ∀ x, 2 < radius x →
        ‖(b t).vel.u x - (b l).vel.u x‖ ≤ C * ‖a t - a l‖) ∧
      (∀ᶠ t in 𝓝 l, binder_type% data in (test_steady q t (b t))) ∧
      (∀ᶠ t in 𝓝 l, c + L (a t) + t • (d + M (a t) + N (a t) (a t)) =
        P (fun x k => lap (b t).vel x k + t * ((b t).vel.d 0 x k - conv (b t).vel.u (b t).vel x k))) ∧
      (∀ i, ∃ hp : 1 ≤ ENNReal.ofReal q, letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp⟩
        ∃ (u w : Lp ℝ (.ofReal q) dx) (A D : E →L[ℝ] Lp ℝ (.ofReal q) dx)
          (Q : E →L[ℝ] E →L[ℝ] Lp ℝ (.ofReal q) dx), ∀ᶠ t in 𝓝 l,
          LpRep q (fun x => lap (b t).vel x i +
            t * ((b t).vel.d 0 x i - conv (b t).vel.u (b t).vel x i)) =
            u + A (a t) + t • (w + D (a t) + Q (a t) (a t))) ∧
      (∀ k : ℕ, let coord := fun t => (Xcoords q (b t).vel)[k]?.getD (1, 0)
        ∃ hp : 1 ≤ ENNReal.ofReal (coord l).1, letI : Fact (1 ≤ ENNReal.ofReal (coord l).1) := ⟨hp⟩
        ∃ (u : Lp ℝ (.ofReal (coord l).1) dx) (A : E →L[ℝ] Lp ℝ (.ofReal (coord l).1) dx),
          ∀ᶠ t in 𝓝 l, LpRep (coord l).1 (coord t).2 = u + A (a t)))
    (bij : ∀ z ∈ B, Function.Bijective (steadyT L M N l z)) :
    AnalyticFlow q b l ∧ (∀ᶠ t in 𝓝 l, Steady q t (b t)) ∧ H1 q l (b l).vel ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 l, ∀ x, 2 < radius x →
      ‖(b t).vel.u x - (b l).vel.u x‖ < ε) := by
  obtain ⟨hc,hv,haB,hbound,hlocal,hp,hgraph,hpatch,htest,hproj,hpr,hvel⟩ := data
  have hsteady := htest.mono fun t ht => test_steady q t (b t) ht
  have hres : ∀ᶠ t in 𝓝 l, c + L (a t) + t • (d + M (a t) + N (a t) (a t)) = 0 := by
    filter_upwards [hsteady,hproj] with t ht he
    exact he.trans (steady_project P q hp t (b t) ht)
  have hk := steady_finite (fun t => N (a t-a l) (a t-a l)) l (steady_restrict N a l hlocal)
  have ha := steady_continuity L M N c d a l B hc hv haB bij hres (steady_bound M N d a l hbound) hk
  have hbij := bij _ haB.self_of_nhds
  have hA := steady_residual c d L M N l a ha hres _ (steadyT_apply L M N l (a l)) hbij
  refine ⟨⟨fun i => pressure_analytic a l hA q b hsteady i (hpr i),?_⟩,hsteady,
    h1_bij _ hbij (steady_graph P q hp l (b l).vel _ hgraph),?_⟩
  · intro k
    let coord := fun t => (Xcoords q (b t).vel)[k]?.getD (1,0)
    exact analytic_coord a l hA (coord l).1 (fun t => (coord t).2) (hvel k)
  · intro ε hε
    obtain ⟨C,hC⟩ := hpatch
    have hlim : Tendsto (fun t => C * ‖a t - a l‖) (𝓝 l) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=C)).mul (ha.tendsto.sub (tendsto_const_nhds (x:=a l))).norm
    filter_upwards [hC, hlim.eventually_lt_const hε] with t ht he x hx
    exact (ht x hx).trans_lt he

#print axioms steady_chart
end Karman.Wake
