import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Cauchy change bound with explicit radii

A function holomorphic and bounded by M on the disc |z − c| < d changes by at most M|w − c|/(d − δ) between c and
any w with |w − c| ≤ δ < d (the estimate of `../karman/notes/rigour/base.md`, "Change of base over the parameter
disc": "the sum of absolute positive Taylor terms at radius .04, divided by .04, is bounded by M/(d − .04)").
`cauchy_change` is the statement for a function with values in any complex normed space; `cauchy_change_pair`
is the case of a pair of complex functions with the Euclidean norm, the form in which the velocity enters
`BaseChangeCertified`.
-/

namespace Karman.Wake
open Metric Set Filter Topology

/-- **Cauchy change bound.** -/
theorem cauchy_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {c : ℂ} {d δ M : ℝ}
    (hδ : 0 ≤ δ) (hδd : δ < d) (hf : DifferentiableOn ℂ f (ball c d)) (hM : ∀ z ∈ ball c d, ‖f z‖ ≤ M)
    {w : ℂ} (hw : ‖w - c‖ ≤ δ) : ‖f w - f c‖ ≤ M / (d - δ) * ‖w - c‖ := by
  have step : ∀ R, 0 < R → R < d - δ → ‖f w - f c‖ ≤ M / R * ‖w - c‖ := by
    intro R hR hRd
    have hderiv : ∀ ζ ∈ closedBall c δ, ‖deriv f ζ‖ ≤ M / R := by
      intro ζ hζ
      have hsub : closedBall ζ R ⊆ ball c d := by
        intro z hz
        rw [mem_closedBall] at hz hζ
        rw [mem_ball]
        calc dist z c ≤ dist z ζ + dist ζ c := dist_triangle _ _ _
          _ < d := by linarith
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hf.diffContOnCl_ball hsub)
        fun z hz => hM z (hsub (sphere_subset_closedBall hz))
    have hdiff : ∀ ζ ∈ closedBall c δ, DifferentiableAt ℂ f ζ := by
      intro ζ hζ
      refine hf.differentiableAt (isOpen_ball.mem_nhds ?_)
      rw [mem_closedBall] at hζ
      rw [mem_ball]
      linarith
    exact (convex_closedBall c δ).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
      (mem_closedBall_self hδ) (by rw [mem_closedBall, dist_eq_norm]; exact hw)
  have hpos : 0 < d - δ := by linarith
  have hT : Tendsto (fun R : ℝ => M / R * ‖w - c‖) (𝓝[<] (d - δ)) (𝓝 (M / (d - δ) * ‖w - c‖)) :=
    (((continuousAt_const.div continuousAt_id hpos.ne').mul continuousAt_const).tendsto).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsLT hpos] with R hR
  exact step R hR.1 hR.2

/-- **Cauchy change bound for a pair** with the Euclidean norm (|a|² + |b|²)^{1/2}. -/
theorem cauchy_change_pair {f g : ℂ → ℂ} {c : ℂ} {d δ M : ℝ} (hδ : 0 ≤ δ) (hδd : δ < d)
    (hf : DifferentiableOn ℂ f (ball c d)) (hg : DifferentiableOn ℂ g (ball c d))
    (hM : ∀ z ∈ ball c d, Real.sqrt (‖f z‖ ^ 2 + ‖g z‖ ^ 2) ≤ M)
    {w : ℂ} (hw : ‖w - c‖ ≤ δ) :
    Real.sqrt (‖f w - f c‖ ^ 2 + ‖g w - g c‖ ^ 2) ≤ M / (d - δ) * ‖w - c‖ := by
  let F : ℂ → EuclideanSpace ℂ (Fin 2) := fun z => (EuclideanSpace.equiv (Fin 2) ℂ).symm ![f z, g z]
  have hnorm : ∀ v : Fin 2 → ℂ, ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm v‖ = Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
    intro v
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rfl
  have hF : DifferentiableOn ℂ F (ball c d) := by
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.differentiable.comp_differentiableOn ?_
    refine differentiableOn_pi.2 fun i => ?_
    fin_cases i
    · simpa using hf
    · simpa using hg
  have hFM : ∀ z ∈ ball c d, ‖F z‖ ≤ M := fun z hz => by
    rw [hnorm]; simpa using hM z hz
  have key := cauchy_change hδ hδd hF hFM hw
  have hsub : F w - F c = (EuclideanSpace.equiv (Fin 2) ℂ).symm ![f w - f c, g w - g c] := by
    simp only [F, ← map_sub]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hsub, hnorm] at key
  simpa using key

end Karman.Wake

#print axioms Karman.Wake.cauchy_change
#print axioms Karman.Wake.cauchy_change_pair
