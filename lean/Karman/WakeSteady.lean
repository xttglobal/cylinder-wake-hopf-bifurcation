import Karman.SteadyChart
import Karman.UniformWake
import Karman.WakeBox
import Karman.WakeFixed
import Karman.SteadyBij
import Karman.SteadyResidual
import Karman.AnalyticCoord
import Karman.FarSup

/-! # Assembly at each steady parameter, including both endpoints -/
namespace Karman.Wake
open Set Filter MeasureTheory
open scoped Topology

section Rectangle
variable {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]

/-- The near coordinate is measured in the metric scaled by 50. -/
noncomputable def nearDist (x y : Near × Outer) := dist x.1 y.1 / 50
noncomputable def outerDist (x y : Near × Outer) := dist x.2 y.2
def wakeRect (o : Near × Outer) := {x | nearDist x o ≤ 0.0000000133 ∧ outerDist x o ≤ 0.00000087}
end Rectangle

/-- Obtain the chart inverses on a closed convex set of possible steady limits.
The contraction estimates for each background use only its common energy bound. -/
theorem chart_solve (b : ℝ → Flow)
    {FullNear FullOuter : Type} [MetricSpace FullNear] [CompleteSpace FullNear]
    [MetricSpace FullOuter] [CompleteSpace FullOuter] [Nonempty (FullNear × FullOuter)]
    {Dom Cod : ℝ → Type} [∀ q, NormedAddCommGroup (Dom q)] [∀ q, NormedSpace ℝ (Dom q)]
    [∀ q, NormedAddCommGroup (Cod q)] [∀ q, NormedSpace ℝ (Cod q)]
    [∀ q, CompleteSpace (Dom q)] [∀ q, CompleteSpace (Cod q)]
    {W : ℝ → Type} [∀ q, TopologicalSpace (W q)]
    (T₀ : ∀ q, ℝ → Dom q →L[ℝ] Cod q)
    (kernel : ∀ l ∈ I, ∀ q, admissible q →
      ∃ (a : ℝ → Dom q) (c d : Cod q) (L M : Dom q →L[ℝ] Cod q)
        (N : Dom q →L[ℝ] Dom q →L[ℝ] Cod q) (B : Set (Dom q)) (P : Field ℝ → Cod q),
      steadyT L M N l (a l) = T₀ q l ∧
      (binder_type% data in (steady_chart (W := W q) b q l a c d L M N B P)) ∧
      ∀ z ∈ B, let T := steadyT L M N l z
      ∃ (S : Set (Cod q)) (Y : Cod q → FullNear × FullOuter → FullNear × FullOuter)
        (sol : Cod q → FullNear × FullOuter → Dom q),
      Dense S ∧ IsClosed (Set.range T) ∧
      Module.finrank ℝ (LinearMap.ker T.toLinearMap) =
        Module.finrank ℝ (Cod q ⧸ LinearMap.range T.toLinearMap) ∧
      FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) ∧
      (∀ f ∈ S, ∀ x y, ∃ a p g r : ℝ,
        0 ≤ a ∧ p ≤ outerDist x y ∧ g ≤ (Box.C : ℝ) * ((Box.slope : ℝ) * outerDist x y) ∧
        a ≤ nearDist x y + (Box.tP : ℝ) * p + (Box.t0 : ℝ) * g ∧
        r ≤ (Box.T : ℝ) * p + (Box.T0 : ℝ) * g + (Box.H : ℝ) * (innerE + innerE) * a ∧
        nearDist (Y f x) (Y f y) ≤ (Box.b : ℝ) * r ∧
        let D := outerDist (Y f x) (Y f y)
        (∀ z < D, ∃ Q u : ℝ, 0 ≤ Q ∧ Q ≤ 0.77 ∧
          z ≤ u + (Q + 0.000000001) * (1 + (Box.slope : ℝ)) * D ∧
          0.23 / (1 - Q) * u ≤ (Box.D : ℝ) * r + (Box.D1 : ℝ) * p +
            (Box.D0 : ℝ) * g + (Box.K : ℝ) * (innerE + innerE) * a)) ∧
      (∀ f ∈ S, ∀ x, Y f x = x → T (sol f x) = f))
    (l : ℝ) (hl : l ∈ I) (q : ℝ) (hq : admissible q) :
    Function.Bijective (T₀ q l) ∧
    (AnalyticFlow q b l ∧ (∀ᶠ t in 𝓝 l, Steady q t (b t)) ∧ H1 q l (b l).vel ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 l, ∀ x, 2 < radius x →
      ‖(b t).vel.u x - (b l).vel.u x‖ < ε)) := by
  obtain ⟨a,c,d,L,M,N,B,P,hT₀,data,hfamily⟩ := kernel l hl q hq
  suffices bij : ∀ z ∈ B, Function.Bijective (steadyT L M N l z) by
    rw [← hT₀]
    exact ⟨bij _ data.2.2.1.self_of_nhds, steady_chart (W := W q) b q l a c d L M N B P data bij⟩
  intro pos hpos
  obtain ⟨S,Y,sol,hS,hclosed,hi,hfin,hΔ,hlift⟩ := hfamily pos hpos
  let T := steadyT L M N l pos
  obtain ⟨hdist',hu',hv',_,_⟩ := wake_product FullNear FullOuter (Classical.arbitrary _)
  have hδ  : ∀ f ∈ S, ∀ x y, ∃ a r : ℝ,
        a ≤ nearDist x y + (Box.e : ℝ) * outerDist x y ∧
        r ≤ ((Box.T + Box.T0 * Box.C * Box.slope) : ℝ) * outerDist x y + (Box.u : ℝ) * a ∧
        nearDist (Y f x) (Y f y) ≤ (Box.b : ℝ) * r ∧
        outerDist (Y f x) (Y f y) ≤ (Box.C : ℝ) * ((Box.D : ℝ) * r +
          ((Box.D1 + Box.D0 * Box.C * Box.slope) : ℝ) * outerDist x y + 2 * (Box.K : ℝ) * innerE * a) := by
    intro f hf z w
    obtain ⟨a,p,g,r,ha,hp,hg,he,hr,hn,hc⟩ := hΔ f hf z w
    exact delta_sup ha hp hg le_rfl le_rfl he hr hn dist_nonneg hc
  exact steady_bij T S hS hclosed hi nearDist outerDist Y sol hdist' hu' hv' hδ hlift

#print axioms chart_solve
/-- The linear estimates give bijectivity for the differential of the
quadratic residual. Apply the analytic implicit theorem to the continuous
trajectory, then transfer the result to each Galdi coordinate. -/
theorem wake_steady (b : ℝ → Flow)
    {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer] [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (v : ℝ → Near × Outer → Jet ℝ) (e : ℝ → Near × Outer → ℝ)
    (image : ∀ l ∈ I, ∀ x ∈ wakeRect o, ∃ p a r : ℝ,
      0 ≤ e l x ∧ p ≤ outerDist x o + (Box.m : ℝ) ∧
      a ≤ (Box.C : ℝ) * ((Box.ma : ℝ) + (outerDist x o)^2 / (Box.kappaA : ℝ)) ∧
      e l x ≤ (Box.X : ℝ) + (Box.tP : ℝ) * p + (Box.t0 : ℝ) * a ∧
      r ≤ (Box.Ts : ℝ) * p + (Box.T0 : ℝ) * a + (Box.rho : ℝ) + (Box.H : ℝ) * (e l x) ^ 2 ∧
      nearDist (F l x) o ≤ (Box.bs : ℝ) * r ∧
      let D := outerDist (F l x) o
      (∀ z < D, ∃ Q u : ℝ, 0 ≤ Q ∧ Q ≤ 0.77 ∧
        z ≤ u + (Q + 0.000000001) * (1 + (Box.slope : ℝ)) * D ∧
        0.23 / (1 - Q) * u ≤ (Box.D : ℝ) * r + (Box.D1 : ℝ) * p + (Box.D0 : ℝ) * a +
          ((Box.q * Box.m) : ℝ) + ((Box.DR * Box.rhoW) : ℝ) + (Box.K : ℝ) * (e l x) ^ 2))
    (difference : ∀ l ∈ I, ∀ x ∈ wakeRect o, ∀ y ∈ wakeRect o, ∃ a p g r : ℝ,
      0 ≤ a ∧ p ≤ outerDist x y ∧ g ≤ (Box.C : ℝ) * ((Box.slope : ℝ) * outerDist x y) ∧
      a ≤ nearDist x y + (Box.tP : ℝ) * p + (Box.t0 : ℝ) * g ∧
      r ≤ (Box.T : ℝ) * p + (Box.T0 : ℝ) * g + (Box.H : ℝ) * (e l x + e l y) * a ∧
      nearDist (F l x) (F l y) ≤ (Box.b : ℝ) * r ∧
      let D := outerDist (F l x) (F l y)
      (∀ z < D, ∃ Q u : ℝ, 0 ≤ Q ∧ Q ≤ 0.77 ∧
        z ≤ u + (Q + 0.000000001) * (1 + (Box.slope : ℝ)) * D ∧
        0.23 / (1 - Q) * u ≤ (Box.D : ℝ) * r + (Box.D1 : ℝ) * p +
          (Box.D0 : ℝ) * g + (Box.K : ℝ) * (e l x + e l y) * a))
    (reflection : ∀ l ∈ I, ∀ x ∈ wakeRect o, Symmetric (v l x))
    (lift : ∀ l ∈ I, ∀ x ∈ wakeRect o, F l x = x →
        v l x = (b l).vel ∧
        (∀ i, MemLp (correctionGrad l (v l x) i) 2 (dx.restrict {x | radius x < 1600})) ∧
        Real.sqrt (∫ y, sq (correctionGrad l (v l x) 0 y) + sq (correctionGrad l (v l x) 1 y)
          ∂(dx.restrict {y | radius y < 1600})) ≤ e l x ∧
        (∀ᵐ y ∂dx, 1600 < radius y → Real.sqrt (sq (correction l (v l x) y)) ≤ 0.35 * outerDist x o))
    {FullNear FullOuter : Type} [MetricSpace FullNear] [CompleteSpace FullNear]
    [MetricSpace FullOuter] [CompleteSpace FullOuter] [Nonempty (FullNear × FullOuter)]
    {Dom Cod : ℝ → Type} [∀ q, NormedAddCommGroup (Dom q)] [∀ q, NormedSpace ℝ (Dom q)]
    [∀ q, NormedAddCommGroup (Cod q)] [∀ q, NormedSpace ℝ (Cod q)]
    [∀ q, CompleteSpace (Dom q)] [∀ q, CompleteSpace (Cod q)]
    {LocalSpace : ℝ → Type} [∀ q, TopologicalSpace (LocalSpace q)]
    (T₀ : ∀ q, ℝ → Dom q →L[ℝ] Cod q)
    (kernel : binder_type% kernel in (chart_solve (FullNear := FullNear) (FullOuter := FullOuter)
      (Dom := Dom) (Cod := Cod) (W := LocalSpace) b T₀))
    : SteadyBranch b ∧ UniformDecay b := by
  have aux := fun l hl q hq => (chart_solve (FullNear := FullNear) (FullOuter := FullOuter)
    (Dom := Dom) (Cod := Cod) (W := LocalSpace) b T₀ kernel l hl q hq).2
  constructor
  case right =>
    apply uniform_wake radius (fun l => (b l).vel.u) I isCompact_Icc
    · intro l hl
      exact (aux l hl 1.1 (by norm_num [admissible])).2.1.self_of_nhds.2.2.2.2.1
    · intro l hl ε hε
      exact (aux l hl 1.1 (by norm_num [admissible])).2.2.2 ε hε
  obtain ⟨hdist,hu,hv,ht₁,ht₂⟩ := wake_product Near Outer o
  obtain ⟨hs,ho⟩ := wake_box nearDist outerDist o hdist hu hv ht₁ ht₂
  intro l hl
  have h := lift l hl
  have im : ∀ l ∈ I, ∀ x ∈ wakeRect o, ∃ p a r : ℝ,
      0 ≤ e l x ∧ p ≤ (Box.P : ℝ) ∧ a ≤ (Box.A : ℝ) ∧
      e l x ≤ (Box.X : ℝ) + (Box.tP : ℝ) * p + (Box.t0 : ℝ) * a ∧
      r ≤ (Box.Ts : ℝ) * p + (Box.T0 : ℝ) * a + (Box.rho : ℝ) + (Box.H : ℝ) * (e l x) ^ 2 ∧
      nearDist (F l x) o ≤ (Box.bs : ℝ) * r ∧
      outerDist (F l x) o ≤ (Box.C : ℝ) * ((Box.D : ℝ) * r + (Box.D1 : ℝ) * p + (Box.D0 : ℝ) * a +
        ((Box.q * Box.m) : ℝ) + ((Box.DR * Box.rhoW) : ℝ) + (Box.K : ℝ) * (e l x) ^ 2) := by
    intro t ht z hz
    obtain ⟨p,a,r,he,hp,ha,hef,hb,hn,hw⟩ := image t ht z hz
    have hm : outerDist z o ≤ (Box.M : ℝ) :=
      hz.2.trans (by norm_num [Box.M])
    obtain ⟨hpp,haa⟩ := annulus_size (show 0 ≤ outerDist z o from dist_nonneg) hm hp ha
    exact ⟨p,a,r,he,hpp,haa,hef,hb,hn,far_sup dist_nonneg hw⟩
  have hE (z) (hz : z ∈ wakeRect o) : e l z ≤ innerE := by
    obtain ⟨p,a,r,he,hp,ha,he',hr,hx,hm⟩ := im l hl z hz
    exact (image_rows he hp ha he' hr hx hm).1
  have dif : ∀ x ∈ wakeRect o, ∀ y ∈ wakeRect o, ∃ a r : ℝ,
      a ≤ nearDist x y + (Box.e : ℝ) * outerDist x y ∧
      r ≤ ((Box.T + Box.T0 * Box.C * Box.slope) : ℝ) * outerDist x y + (Box.u : ℝ) * a ∧
      nearDist (F l x) (F l y) ≤ (Box.b : ℝ) * r ∧
      outerDist (F l x) (F l y) ≤ (Box.C : ℝ) * ((Box.D : ℝ) * r +
        ((Box.D1 + Box.D0 * Box.C * Box.slope) : ℝ) * outerDist x y + 2 * (Box.K : ℝ) * innerE * a) := by
    intro z hz w hw
    obtain ⟨a,p,g,r,ha,hp,hg,he,hr,hn,hc⟩ := difference l hl z hz w hw
    exact delta_sup ha hp hg (hE z hz) (hE w hw) he hr hn dist_nonneg hc
  obtain ⟨x,hx,hF,hr,hw⟩ := wake_fixed (l:=l) nearDist outerDist o (F l) hdist hu hv (wakeRect o) hs ho (fun _ => Iff.rfl)
    (e l) (im l hl) dif id (v l) (fun _ hx => hx) (fun _ _ => rfl)
    (fun x hx _ => reflection l hl x hx)
    (fun x hs hf => (h x hs hf).2.1) (fun x hs hf => (h x hs hf).2.2.1)
    (fun x hs hf => (h x hs hf).2.2.2)
  rw [(h x hx hF).1] at hr hw
  refine ⟨hr,hw,?_⟩
  intro q hq
  obtain ⟨h1,h2,h3,_⟩ := aux l hl q hq
  exact ⟨h1,h2,h3⟩

#print axioms wake_steady
end Karman.Wake
