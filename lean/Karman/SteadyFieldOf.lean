import Karman.RemAssembly
import Karman.WakeSteady
import Karman.AgreeBoot

/-!
# `SteadyField` from the steady branch's own bounds

`SteadyField` (`RemAssembly.lean`) asked again for two bounds the steady chain already proves for the fixed point:
the inner energy ∫_{1<r<1600} |∇g|² ≤ (1.437e-8)² and the outer bound |g| ≤ 2e-6 for r ≥ 1600. `WakeBounds`
(`Statement.lean`), which `wake_steady` derives from `image`, `difference`, `lift` and `kernel`, gives
√∫_{r<1600} |G|² < 1.437e-8 for the correction gradient G and |g| ≤ 3.045e-7 a.e. on r > 1600.

What is left, `SteadyReg`: the correction is measurable and bounded, it has a bounded Lipschitz representative φ
vanishing on the wall whose a.e. classical partials equal the correction gradient on the annulus, and the tight
energy bound on the tight interval.

* `wake_branch_of`: `SteadyBranch (wakeFlow …)` from the binders of `cylinder_wake` (the call of `Main.lean`).
* `steadyField_of`: `SteadyField` from `WakeBounds` on I and `SteadyReg`.
-/

noncomputable section
namespace Karman.Wake
open Metric Filter Set MeasureTheory
open scoped Topology

/-- What `SteadyField` needs beyond `WakeBounds`: regularity of the correction, the identification of the
a.e. classical partials of its Lipschitz representative with `correctionGrad`, and the tight energy bound. -/
def SteadyReg {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow) : Prop :=
  ∀ l ∈ Ioo (23.4607 : ℝ) 23.4672,
    let u := (wakeFlow o F raw outside l).vel
    let g := correction l u
    Measurable g ∧ (∃ B : ℝ, ∀ x k, |g x k| ≤ B) ∧
    ∃ φ : Point → Idx → ℝ, Measurable φ ∧ (∃ B : ℝ, ∀ x k, |φ x k| ≤ B) ∧
      (∃ K : NNReal, LipschitzWith K φ) ∧ (∀ x, radius x = 1 → φ x = 0) ∧ φ =ᵐ[dx] g ∧
      (∀ i k, (fun x => partialD i φ x k) =ᵐ[volume.restrict (Annulus.annulus 1600)]
        fun x => correctionGrad l u i x k) ∧
      (l ∈ Icc 23.463916 23.464021 → ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x ≤ JetData.tightG ^ 2)

lemma radius_smul {t : ℝ} (ht : 0 ≤ t) (x : Point) : radius (t • x) = t * radius x := by
  unfold radius
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    show (t * x.1) ^ 2 + (t * x.2) ^ 2 = t ^ 2 * (x.1 ^ 2 + x.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma restrict_inner_eq : dx.restrict {x : Point | radius x < 1600} = volume.restrict (Annulus.annulus 1600) := by
  rw [dx, Measure.restrict_restrict (measurableSet_lt continuous_radius.measurable measurable_const)]
  congr 1
  ext x
  simp only [Annulus.annulus, Ω, mem_inter_iff, mem_setOf_eq]
  exact and_comm

/-- An a.e. bound on the open set r > R for a continuous field holds everywhere on r ≥ R. -/
lemma outer_bound_of_ae {φ : Point → Idx → ℝ} (hφ : Continuous φ) {R c : ℝ} (hR : 1 ≤ R)
    (h : ∀ᵐ x ∂dx, R < radius x → sq (φ x) ≤ c) : ∀ x, R ≤ radius x → sq (φ x) ≤ c := by
  have hsq : Continuous fun x => sq (φ x) := by
    unfold sq
    have h0 : Continuous fun x => φ x 0 := (continuous_apply 0).comp hφ
    have h1 : Continuous fun x => φ x 1 := (continuous_apply 1).comp hφ
    fun_prop
  set S := {x : Point | R < radius x} ∩ {x | c < sq (φ x)}
  have hS : IsOpen S :=
    (isOpen_lt continuous_const continuous_radius).inter (isOpen_lt continuous_const hsq)
  have hSΩ : S ⊆ Ω := fun x hx => lt_of_le_of_lt hR hx.1
  have hnull : volume S = 0 := by
    have h0 : dx S = 0 := by
      rw [ae_iff] at h
      refine measure_mono_null (fun x hx => ?_) h
      simp only [mem_setOf_eq, Classical.not_imp, not_le]
      exact hx
    rwa [dx, Measure.restrict_apply hS.measurableSet, inter_eq_left.2 hSΩ] at h0
  have hempty : S = ∅ := (hS.measure_eq_zero_iff volume).1 hnull
  have hopen : ∀ x, R < radius x → sq (φ x) ≤ c := fun x hx => by
    by_contra hc
    have : x ∈ S := ⟨hx, lt_of_not_ge hc⟩
    rw [hempty] at this
    exact this
  intro x hx
  have hr : 0 < radius x := lt_of_lt_of_le (by linarith) hx
  have hlim : Tendsto (fun t : ℝ => sq (φ (t • x))) (𝓝[>] 1) (𝓝 (sq (φ x))) := by
    have : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
      have hc : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    exact (hsq.tendsto x).comp this
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  apply hopen
  rw [radius_smul (by linarith)]
  nlinarith

/-- **`SteadyField` from `WakeBounds` on I and `SteadyReg`.** -/
theorem steadyField_of {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (hB : ∀ l ∈ I, WakeBounds l (wakeFlow o F raw outside l).vel)
    (hR : SteadyReg o F raw outside) : SteadyField o F raw outside := by
  intro l hl
  have hlI : l ∈ I := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  obtain ⟨hgm, hgB, φ, hφm, hφB, ⟨K, hK⟩, h1, hφg, hd, ht⟩ := hR l hl
  obtain ⟨-, hsq, hout⟩ := hB l hlI
  refine ⟨hgm, hgB, φ, hφm, hφB, ⟨K, hK⟩, h1, hφg, ?_, ht, ?_⟩
  · -- the energy clause
    set u := (wakeFlow o F raw outside l).vel
    have hae : (fun x => Annulus.gradSq φ x) =ᵐ[volume.restrict (Annulus.annulus 1600)]
        fun x => sq (correctionGrad l u 0 x) + sq (correctionGrad l u 1 x) := by
      filter_upwards [hd 0 0, hd 0 1, hd 1 0, hd 1 1] with x h00 h01 h10 h11
      simp only [Annulus.gradSq, sq, Fin.sum_univ_two]
      rw [h00, h01, h10, h11]
    rw [integral_congr_ae hae, ← restrict_inner_eq]
    have hnn : 0 ≤ ∫ x, sq (correctionGrad l u 0 x) + sq (correctionGrad l u 1 x)
        ∂(dx.restrict {x : Point | radius x < 1600}) :=
      integral_nonneg fun x => by unfold sq; positivity
    exact ((Real.sqrt_lt' (by norm_num)).1 hsq).le
  · -- the outer clause
    have hφc : Continuous φ := hK.continuous
    have hae : ∀ᵐ x ∂dx, (1600 : ℝ) < radius x → sq (φ x) ≤ 0.0000003045 ^ 2 := by
      filter_upwards [hout, hφg] with x hx hxg hr
      rw [hxg]
      exact (Real.sqrt_le_left (by norm_num)).1 (hx hr)
    intro x hx
    have hx' : (1600 : ℝ) ≤ radius x := not_lt.1 hx
    have := outer_bound_of_ae hφc (by norm_num) hae x hx'
    have e : φ x 0 ^ 2 + φ x 1 ^ 2 = sq (φ x) := rfl
    rw [e]
    exact this.trans (by norm_num)

/-- `SteadyBranch` of the wake flow from the binders `image`, `difference`, `lift`, `kernel` of `cylinder_wake`
(the call of `Main.lean`, unchanged). -/
theorem wake_branch_of {Near Outer : Type} [MetricSpace Near] [CompleteSpace Near] [MetricSpace Outer]
    [CompleteSpace Outer]
    (o : Near × Outer)
    (F : ℝ → Near × Outer → Near × Outer) (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow)
    (e : ℝ → Near × Outer → ℝ)
    (image : binder_type% image in (wake_identify o F raw outside e))
    (difference : binder_type% difference in (wake_identify o F raw outside e))
    {Ann Rows Bounded : Type} [AddCommGroup Ann] [AddCommGroup Rows] [NormedAddCommGroup Bounded]
    (lift : ∀ l ∈ I, ∀ x ∈ wakeRect o, F l x = x →
        (∀ i, MemLp (correctionGrad l (mirrorFlow l (raw l x)).vel i) 2 (dx.restrict {x | radius x < 1600})) ∧
        Real.sqrt (∫ y, sq (correctionGrad l (mirrorFlow l (raw l x)).vel 0 y) +
          sq (correctionGrad l (mirrorFlow l (raw l x)).vel 1 y)
          ∂(dx.restrict {y | radius y < 1600})) ≤ e l x ∧
        ∃ (K Ki Ko : Ann →+ Rows) (r : Rows →+ Ann) (P : Rows → Field ℝ)
          (u z c y₀ y₁ obs R f₀ f₁ n₀ n₁ b₁ : Rows) (j : Bounded →+ Ann) (L : Ann → Prop),
          (∀ y, Ki y + Ko y = K y) ∧ z = c + y₀ + y₁ ∧
          c = obs - K (r c) - Ki (r y₁) ∧ y₀ = -(f₀ + n₀ + K (r y₀)) ∧
          y₁ = -(f₁ + b₁ + n₁ + Ko (r y₁)) ∧ R = obs - (f₀ + f₁) ∧
          u = R - (K (r u) + b₁ + (n₀ + n₁)) ∧ Function.Injective j ∧
          (∀ y, L (-r (K y))) ∧ (∀ y, L y → ∃ d, j d = -r (K y)) ∧
          (∀ d, ∃ d', j d' = -r (K (j d)) ∧ ‖d'‖ ≤ 0.770000001 * ‖d‖) ∧
          (∀ᵐ y ∂dx, 1600 < radius y → correction l (mirrorFlow l (raw l x)).vel y = P z y) ∧
          (∀ᵐ y ∂dx, 1600 < radius y → Real.sqrt (sq (P u y)) ≤ 0.35 * outerDist x o))
    {FullNear FullOuter : Type} [MetricSpace FullNear] [CompleteSpace FullNear]
    [MetricSpace FullOuter] [CompleteSpace FullOuter] [Nonempty (FullNear × FullOuter)]
    {Dom Cod : ℝ → Type} [∀ q, NormedAddCommGroup (Dom q)] [∀ q, NormedSpace ℝ (Dom q)]
    [∀ q, NormedAddCommGroup (Cod q)] [∀ q, NormedSpace ℝ (Cod q)]
    [∀ q, CompleteSpace (Dom q)] [∀ q, CompleteSpace (Cod q)]
    {LocalSpace : ℝ → Type} [∀ q, TopologicalSpace (LocalSpace q)]
    (T₀ : ∀ q, ℝ → Dom q →L[ℝ] Cod q)
    (kernel : binder_type% kernel in (chart_solve (FullNear := FullNear) (FullOuter := FullOuter)
      (Dom := Dom) (Cod := Cod) (W := LocalSpace) (wakeFlow o F raw outside) T₀)) :
    SteadyBranch (wakeFlow o F raw outside) :=
  (wake_steady (FullNear := FullNear) (FullOuter := FullOuter)
    (Dom := Dom) (Cod := Cod) (LocalSpace := LocalSpace) (wakeFlow o F raw outside) o F
    (fun l x => (mirrorFlow l (raw l x)).vel) e image difference
    (fun l _ x _ => mirror_symmetric l (raw l x)) (by
      intro l hl x hx he
      have hv := congrArg Flow.vel (wake_identify o F raw outside e image difference l hl x hx he)
      obtain ⟨hm,hn,K,Ki,Ko,r,P,u,z,c,y₀,y₁,obs,R,f₀,f₁,n₀,n₁,b₁,j,L,
        hs,hz,hc,hy₀,hy₁,hR,hu,hj,h8,hb,hq,hcor,hout⟩ := lift l hl x hx he
      exact ⟨hv,hm,hn,agree_boot K Ki Ko r P u z c y₀ y₁ obs R f₀ f₁ n₀ n₁ b₁
        hs hz hc hy₀ hy₁ hR hu j hj L h8 hb hq hcor hout⟩) T₀ kernel).1

#print axioms steadyField_of
#print axioms wake_branch_of

end Karman.Wake
