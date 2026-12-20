import Karman.SeamLipschitz

/-! # The seam Lipschitz bound on a small ball (envelope lane, knot lines)

`Seam.lipschitzOn_of_seams` asks for a circle about 0 inside S only to have one point of S off every seam line.
`lipschitzOn_of_seams_pt` takes that point as the hypothesis; `exists_off_lines` supplies it in any ball, so
`lipschitzOn_ball_of_seams` holds on every ball. With `norm_fderiv_le_of_lipschitzOn` it bounds ‖DG(x)‖ at a point x on a
knot circle or ray from the bound at the good points nearby (`notes/lean/envelope-plan.md`, "Knot lines").
-/

noncomputable section
namespace Karman.Wake.Seam
open Set Filter Metric
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology F]

/-- `lipschitzOn_of_seams` with a point of S off every seam line in place of a circle. -/
theorem lipschitzOn_of_seams_pt {G : ℝ × ℝ → F} {S : Set (ℝ × ℝ)} {L : NNReal} (hS : Convex ℝ S)
    {w : ℝ × ℝ} (hw : w ∈ S) (hG : Continuous G) (R A : Finset ℝ) (hwl : ∀ b ∈ A, lineF b w ≠ 0)
    (hd : ∀ u ∈ S, Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
      (∀ b ∈ A, lineF b u ≠ 0) → DifferentiableAt ℝ G u ∧ ‖fderiv ℝ G u‖ ≤ L) :
    LipschitzOnWith L G S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (G x), norm_sub_rev x]
  by_cases hxy : x = y
  · subst hxy
    simp
  set E : Set ℝ := ⋃ b ∈ (A : Set ℝ), {ε : ℝ | lineF b x + ε * lineF b (w - x) = 0} with hE
  have hEf : E.Finite := Set.Finite.biUnion A.finite_toSet fun b hb => affine_finite fun h => by
    apply hwl b hb
    have := lineF_sub b w x
    rw [h.1, h.2] at this
    linarith
  have hEv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 ∧ ε ∉ E := by
    have h1 : (E \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
      (hEf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε h0 hE1 h1'
    refine ⟨⟨h0, h1'⟩, fun hm => hE1 ⟨hm, ?_⟩⟩
    exact ne_of_gt h0
  have hf : Continuous fun ε : ℝ => ‖G (y + ε • (w - y)) - G (x + ε • (w - x))‖ :=
    ((hG.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      (hG.comp (continuous_const.add (continuous_id.smul continuous_const)))).norm
  have hg : Continuous fun ε : ℝ => (L : ℝ) * ‖(y + ε • (w - y)) - (x + ε • (w - x))‖ :=
    continuous_const.mul (((continuous_const.add (continuous_id.smul continuous_const)).sub
      (continuous_const.add (continuous_id.smul continuous_const))).norm)
  refine le_of_tendsto_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (hf.tendsto' 0 _ (by simp)))
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (hg.tendsto' 0 _ (by simp))) ?_
  filter_upwards [hEv] with ε hε
  have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.1.le, hε.1.2.le⟩
  refine generic_bound hS L.2 hG R A hd (hS.add_smul_sub_mem hx hw hεI)
    (hS.add_smul_sub_mem hy hw hεI) ?_ ?_
  · intro h
    apply hxy
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul] at h1 h2
    have hne : (1 - ε) ≠ 0 := by linarith [hε.1.2]
    have e1 : (1 - ε) * (x.1 - y.1) = 0 := by linear_combination h1
    have e2 : (1 - ε) * (x.2 - y.2) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 e1 with h | h
    · exact absurd h hne
    rcases mul_eq_zero.1 e2 with h' | h'
    · exact absurd h' hne
    exact Prod.ext (by linarith) (by linarith)
  · intro b hb hz
    apply hε.2
    refine Set.mem_biUnion (Finset.mem_coe.2 hb) ?_
    show lineF b x + ε * lineF b (w - x) = 0
    rw [← lineF_seg]
    exact hz.1

/-- Every ball has a point off finitely many lines through 0. -/
lemma exists_off_lines (x : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) (A : Finset ℝ) :
    ∃ w ∈ ball x ε, ∀ b ∈ A, lineF b w ≠ 0 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ∀ b ∈ A, Real.sin (b - θ) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply Cardinal.not_countable_real
    refine (Set.Countable.biUnion A.countable_toSet fun b _ =>
      Set.countable_range (fun n : ℤ => b - n * Real.pi)).mono ?_
    intro θ _
    obtain ⟨b, hb, hs⟩ := hcon θ
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    exact Set.mem_biUnion (Finset.mem_coe.2 hb) ⟨n, by simp only; linarith⟩
  set v : ℝ × ℝ := (Real.cos θ, Real.sin θ)
  have hv : ∀ b ∈ A, lineF b v = Real.sin (b - θ) := fun b _ => by
    show Real.cos θ * Real.sin b - Real.sin θ * Real.cos b = _
    rw [Real.sin_sub]; ring
  set E : Set ℝ := ⋃ b ∈ (A : Set ℝ), {t : ℝ | lineF b x + t * lineF b v = 0}
  have hEf : E.Finite := Set.Finite.biUnion A.finite_toSet fun b hb => affine_finite fun h => by
    exact hθ b hb (by rw [← hv b hb]; exact h.2)
  obtain ⟨t, ht, htE⟩ := ((Set.Ioo_infinite hε).sdiff hEf).nonempty
  refine ⟨x + t • v, ?_, fun b hb h0 => htE (Set.mem_biUnion (Finset.mem_coe.2 hb) ?_)⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    have hv1 : ‖v‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one θ)
        (by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one θ)
    calc t * ‖v‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hv1 ht.1.le
      _ < ε := by linarith [ht.2]
  · show lineF b x + t * lineF b v = 0
    have : lineF b (x + t • v) = lineF b x + t * lineF b v := by
      simp only [lineF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [← this]; exact h0

/-- **The seam Lipschitz bound on a ball.** -/
theorem lipschitzOn_ball_of_seams {G : ℝ × ℝ → F} {L : NNReal} (x : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε)
    (hG : Continuous G) (R A : Finset ℝ)
    (hd : ∀ u ∈ ball x ε, Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
      (∀ b ∈ A, lineF b u ≠ 0) → DifferentiableAt ℝ G u ∧ ‖fderiv ℝ G u‖ ≤ L) :
    LipschitzOnWith L G (ball x ε) := by
  obtain ⟨w, hw, hwl⟩ := exists_off_lines x hε A
  exact lipschitzOn_of_seams_pt (convex_ball x ε) hw hG R A hwl hd

/-- **The derivative bound at every point** (a knot point included) from the bound at the good points of a ball. -/
theorem norm_fderiv_le_of_seams {G : ℝ × ℝ → F} {L : NNReal} (x : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε)
    (hG : Continuous G) (R A : Finset ℝ)
    (hd : ∀ u ∈ ball x ε, Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
      (∀ b ∈ A, lineF b u ≠ 0) → DifferentiableAt ℝ G u ∧ ‖fderiv ℝ G u‖ ≤ L) :
    ‖fderiv ℝ G x‖ ≤ L :=
  norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds x hε) (lipschitzOn_ball_of_seams x hε hG R A hd)

end Karman.Wake.Seam

#print axioms Karman.Wake.Seam.lipschitzOn_ball_of_seams
#print axioms Karman.Wake.Seam.norm_fderiv_le_of_seams
