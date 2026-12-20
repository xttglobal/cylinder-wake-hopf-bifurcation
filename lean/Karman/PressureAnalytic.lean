import Karman.Statement
import Karman.SteadyIFT

/-! # Analyticity of the pressure gradient from the steady equation -/

namespace Karman.Wake

open MeasureTheory Filter
open scoped Topology

/-- Almost everywhere equality preserves the chosen Lᵖ class, including off its domain. -/
theorem LpRep_congr_ae (q : ℝ) {f g : Point → ℝ} (hfg : f =ᵐ[dx] g) :
    LpRep q f = LpRep q g := by
  unfold LpRep
  by_cases hf : MemLp f (.ofReal q) dx
  · have hg := hf.ae_eq hfg
    rw [dif_pos hf, dif_pos hg]
    exact hf.toLp_congr hg hfg
  · have hg : ¬ MemLp g (.ofReal q) dx := mt (memLp_congr_ae hfg).mpr hf
    rw [dif_neg hf, dif_neg hg]

/-- Recover each pressure coordinate from the quadratic velocity expression along the branch. -/
theorem pressure_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ → E) (l : ℝ) (ha : AnalyticAt ℝ a l) (q : ℝ) (b : ℝ → Flow)
    (hs : ∀ᶠ t in 𝓝 l, Steady q t (b t)) (i : Idx)
    (hc : ∃ hp : 1 ≤ ENNReal.ofReal q, letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp⟩
      ∃ (u w : Lp ℝ (.ofReal q) dx) (A B : E →L[ℝ] Lp ℝ (.ofReal q) dx)
        (Q : E →L[ℝ] E →L[ℝ] Lp ℝ (.ofReal q) dx), ∀ᶠ t in 𝓝 l,
        LpRep q (fun x => lap (b t).vel x i +
          t * ((b t).vel.d 0 x i - conv (b t).vel.u (b t).vel x i)) =
          u + A (a t) + t • (w + B (a t) + Q (a t) (a t))) :
    AnalyticLp q (fun t x => (b t).pr.grad x i) l := by
  obtain ⟨hp, h⟩ := hc
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp⟩
  obtain ⟨u, w, A, B, Q, he⟩ := h
  refine ⟨hp, ?_⟩
  have hpoly : AnalyticAt ℝ (fun t : ℝ => u + A (a t) + t • (w + B (a t) + Q (a t) (a t))) l :=
    (steady_poly u w A B Q l (a l)).comp₂ analyticAt_id ha
  apply hpoly.congr
  filter_upwards [hs, he] with t ht heq
  exact heq.symm.trans (LpRep_congr_ae q (ht.2.2.2.2.2.mono fun _ hx => hx i))

#print axioms LpRep_congr_ae
#print axioms pressure_analytic

end Karman.Wake
