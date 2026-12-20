import Karman.BaseBound
import Karman.SeamLipschitz
import Karman.TrialStream

/-!
# A bounded Lipschitz representative of the transport field from a Lipschitz bound on ∇Ψ

If `fderiv ℝ (baseStream l)` is Lipschitz on the closed Euclidean disc of radius ρ = exp ξL, then there is a
bounded b : Point → Idx → ℝ with Lipschitz components that equals `transportField l` on
Ω ∩ `baseOpen l` ∩ {radius < ρ}: the body of the premise `hRepLoc` of `cylinder_wake_rem5`.

Route: each partial derivative x ↦ fderiv Ψ x v (v = (0,1), (1,0), sup norm 1) is Lipschitz on the disc with the
same constant; McShane-extend it (`LipschitzOnWith.extend_real`) and clip to [-M, M], M a bound on the disc
(from the Lipschitz bound and the value at 0). Clipping keeps the constant and the values on the disc.
-/

noncomputable section
namespace Karman.Wake
namespace RepLoc
open Set

/-- A point of the Euclidean disc of radius ρ has sup norm at most ρ. -/
lemma norm_le_of_mem_disc {ρ : ℝ} {x : Point} (hx : x ∈ Seam.disc ρ) : ‖x‖ ≤ ρ := by
  have hx' : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ ρ := hx
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ((Real.abs_le_sqrt ?_).trans hx') ((Real.abs_le_sqrt ?_).trans hx')
  · nlinarith [sq_nonneg x.2]
  · nlinarith [sq_nonneg x.1]

/-- Evaluation at a vector of norm ≤ 1 keeps a Lipschitz bound on a set. -/
lemma lipOn_apply {f : Point → (Point →L[ℝ] ℝ)} {L : NNReal} {s : Set Point}
    (hf : LipschitzOnWith L f s) (v : Point) (hv : ‖v‖ ≤ 1) :
    LipschitzOnWith L (fun x => f x v) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, ← ContinuousLinearMap.sub_apply]
  calc ‖(f x - f y) v‖ ≤ ‖f x - f y‖ * ‖v‖ := (f x - f y).le_opNorm v
    _ ≤ ‖f x - f y‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = dist (f x) (f y) := by rw [mul_one, dist_eq_norm]
    _ ≤ L * dist x y := hf.dist_le_mul x hx y hy

/-- McShane extension followed by clipping to [-M, M]. -/
lemma clip_ext {s : Set Point} {g : Point → ℝ} {K : NNReal} (hg : LipschitzOnWith K g s) {M : ℝ}
    (hM : ∀ x ∈ s, |g x| ≤ M) (hM0 : 0 ≤ M) :
    ∃ c : Point → ℝ, LipschitzWith K c ∧ (∀ x, |c x| ≤ M) ∧ ∀ x ∈ s, c x = g x := by
  obtain ⟨e, he, heq⟩ := hg.extend_real
  refine ⟨fun x => max (min (e x) M) (-M), (he.min_const M).max_const (-M), ?_, ?_⟩
  · intro x
    show |max (min (e x) M) (-M)| ≤ M
    rw [abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  · intro x hx
    have h := hM x hx
    rw [abs_le] at h
    show max (min (e x) M) (-M) = g x
    rw [← heq hx, min_eq_left h.2, max_eq_left h.1]

/-- A function Lipschitz on s ∋ 0 with s inside the sup-norm ball of radius ρ is bounded on s. -/
lemma bound_on {s : Set Point} {g : Point → ℝ} {K : NNReal} (hg : LipschitzOnWith K g s) {ρ : ℝ}
    (h0 : (0 : Point) ∈ s) (hs : ∀ x ∈ s, ‖x‖ ≤ ρ) :
    ∀ x ∈ s, |g x| ≤ |g 0| + K * ρ := by
  intro x hx
  have h1 : dist (g x) (g 0) ≤ K * dist x 0 := hg.dist_le_mul x hx 0 h0
  rw [dist_zero_right] at h1
  have h2 : (K : ℝ) * ‖x‖ ≤ K * ρ := mul_le_mul_of_nonneg_left (hs x hx) K.2
  have h3 : |g x| ≤ |g 0| + |g x - g 0| := by
    have := abs_add_le (g 0) (g x - g 0)
    rwa [add_sub_cancel] at this
  rw [Real.dist_eq] at h1
  linarith

end RepLoc

open RepLoc in
theorem repLoc_of_lip (l : ℝ)
    (hLip : ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ (baseStream l)) (Seam.disc (Real.exp TrialStream.ξL))) :
    ∃ (b : Point → Idx → ℝ) (Kb Bb : NNReal),
      (∀ i, LipschitzWith Kb (fun x => (b x i : ℂ))) ∧ (∀ x i, ‖(b x i : ℂ)‖ ≤ Bb) ∧
      ∀ y ∈ Ω ∩ baseOpen l, radius y < Real.exp TrialStream.ξL → ∀ i,
        b y i = transportField l y i := by
  obtain ⟨L, hL⟩ := hLip
  set ρ := Real.exp TrialStream.ξL with hρ
  set D := Seam.disc ρ with hD
  have h0 : (0 : Point) ∈ D := by
    show Real.sqrt ((0 : Point).1 ^ 2 + (0 : Point).2 ^ 2) ≤ ρ
    have : Real.sqrt ((0 : Point).1 ^ 2 + (0 : Point).2 ^ 2) = 0 := by simp
    rw [this]; exact (Real.exp_pos _).le
  have hs : ∀ x ∈ D, ‖x‖ ≤ ρ := fun x hx => norm_le_of_mem_disc hx
  have hv0 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by rw [Prod.norm_def]; simp
  have hv1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by rw [Prod.norm_def]; simp
  set g₀ : Point → ℝ := fun x => fderiv ℝ (baseStream l) x ((0 : ℝ), (1 : ℝ)) with hg₀
  set g₁ : Point → ℝ := fun x => fderiv ℝ (baseStream l) x ((1 : ℝ), (0 : ℝ)) with hg₁
  have hL₀ : LipschitzOnWith L g₀ D := lipOn_apply hL _ hv0
  have hL₁ : LipschitzOnWith L g₁ D := lipOn_apply hL _ hv1
  set M : ℝ := max |g₀ 0| |g₁ 0| + L * ρ with hM
  have hM0 : 0 ≤ M :=
    add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (mul_nonneg L.2 (Real.exp_pos _).le)
  have hB₀ : ∀ x ∈ D, |g₀ x| ≤ M := fun x hx =>
    (bound_on hL₀ h0 hs x hx).trans (add_le_add (le_max_left _ _) le_rfl)
  have hB₁ : ∀ x ∈ D, |g₁ x| ≤ M := fun x hx =>
    (bound_on hL₁ h0 hs x hx).trans (add_le_add (le_max_right _ _) le_rfl)
  obtain ⟨c₀, hc₀L, hc₀B, hc₀E⟩ := clip_ext hL₀ hB₀ hM0
  obtain ⟨c₁, hc₁L, hc₁B, hc₁E⟩ := clip_ext hL₁ hB₁ hM0
  let b : Point → Idx → ℝ := fun x i => e₁ i + (if i = 0 then c₀ x - 1 else -c₁ x)
  have hb0 : ∀ x, b x 0 = e₁ 0 + (c₀ x - 1) := fun x => by
    show e₁ 0 + (if (0 : Idx) = 0 then c₀ x - 1 else -c₁ x) = _
    rw [if_pos rfl]
  have hb1 : ∀ x, b x 1 = e₁ 1 + -c₁ x := fun x => by
    show e₁ 1 + (if (1 : Idx) = 0 then c₀ x - 1 else -c₁ x) = _
    rw [if_neg (by decide)]
  have he : ∀ i, |e₁ i| ≤ 1 := fun i => by unfold e₁; split_ifs <;> simp
  have hbL : ∀ i, LipschitzWith L (fun x => b x i) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      show dist (b x 0) (b y 0) ≤ _
      rw [hb0, hb0, Real.dist_eq, show e₁ 0 + (c₀ x - 1) - (e₁ 0 + (c₀ y - 1)) = c₀ x - c₀ y by ring,
        ← Real.dist_eq]
      exact hc₀L.dist_le_mul x y
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      show dist (b x 1) (b y 1) ≤ _
      rw [hb1, hb1, Real.dist_eq, show e₁ 1 + -c₁ x - (e₁ 1 + -c₁ y) = -(c₁ x - c₁ y) by ring, abs_neg,
        ← Real.dist_eq]
      exact hc₁L.dist_le_mul x y
  have hbB : ∀ x i, |b x i| ≤ M + 2 := by
    intro x
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hb0]
      have h1 := he 0
      have h2 : |c₀ x - 1| ≤ M + 1 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hc₀B x])
      exact (abs_add_le _ _).trans (by linarith)
    · rw [hb1]
      have h1 := he 1
      have h2 : |-c₁ x| ≤ M := by rw [abs_neg]; exact hc₁B x
      exact (abs_add_le _ _).trans (by linarith)
  refine ⟨b, L, ⟨M + 2, by linarith⟩, ?_, ?_, ?_⟩
  · intro i
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact (hbL i).dist_le_mul x y
  · intro x i
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hbB x i
  · intro y hy hr i
    have hyD : y ∈ D := by
      show Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ ρ
      exact hr.le
    show e₁ i + (if i = 0 then c₀ y - 1 else -c₁ y) = e₁ i + baseField l y i
    rw [baseField_apply, if_pos hy.2, hc₀E y hyD, hc₁E y hyD]
    rfl

end Karman.Wake
