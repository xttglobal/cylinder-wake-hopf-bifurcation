import Karman.LipCountable
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Lipschitz bound on a convex set from a derivative bound off finitely many circles and lines

`notes/lean/basestream-c1-done.md` (step 2 of `notes/lean/rep-cartesian-plan.md`, its geometric half).
A continuous G : ℝ² → F, differentiable with ‖DG‖ ≤ L at every point of a convex set S containing a circle about 0
off finitely many circles centred at 0 (radii in R) and finitely many lines through 0 (the lines
u₁ sin b = u₂ cos b, b ∈ A), is L-Lipschitz on S (`lipschitzOn_of_seams`; the closed Euclidean disc:
`lipschitzOn_disc_of_seams`).

A segment not contained in one of the lines meets the seams at finitely many parameters
(`norm_sub_le_segment_off_countable` applies). Any pair is the limit of such pairs: move both ends towards a
point w off every line (`x + ε(w − x)`, `y + ε(w − y)`), and let ε ↓ 0.
-/

noncomputable section
namespace Karman.Wake.Seam
open Set Filter Metric
open scoped Topology

lemma quad_finite {α β γ : ℝ} (hα : α ≠ 0) : {t : ℝ | α * (t * t) + β * t + γ = 0}.Finite := by
  by_cases hd : 0 ≤ discrim α β γ
  · refine (Set.toFinite ({(-β + Real.sqrt (discrim α β γ)) / (2 * α),
      (-β - Real.sqrt (discrim α β γ)) / (2 * α)} : Set ℝ)).subset ?_
    intro t ht
    have h := (quadratic_eq_zero_iff hα (Real.mul_self_sqrt hd).symm t).1 ht
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · convert Set.finite_empty
    ext t
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    exact quadratic_ne_zero_of_discrim_ne_sq (fun s hs => hd (hs ▸ sq_nonneg s)) t

lemma affine_finite {α β : ℝ} (h : ¬(α = 0 ∧ β = 0)) : {t : ℝ | α + t * β = 0}.Finite := by
  by_cases hβ : β = 0
  · have hα : α ≠ 0 := fun h0 => h ⟨h0, hβ⟩
    convert Set.finite_empty
    ext t
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, hβ, mul_zero, add_zero]
    exact hα
  · refine (Set.finite_singleton (-α / β)).subset ?_
    intro t ht
    simp only [mem_setOf_eq] at ht
    simp only [mem_singleton_iff]
    field_simp
    linarith

/-- The line through 0 with direction angle b is the zero set of `lineF b`. -/
def lineF (b : ℝ) (u : ℝ × ℝ) : ℝ := u.1 * Real.sin b - u.2 * Real.cos b

lemma lineF_seg (b : ℝ) (x y : ℝ × ℝ) (t : ℝ) :
    lineF b (x + t • (y - x)) = lineF b x + t * lineF b (y - x) := by
  simp only [lineF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

lemma lineF_sub (b : ℝ) (u v : ℝ × ℝ) : lineF b (u - v) = lineF b u - lineF b v := by
  simp only [lineF, Prod.fst_sub, Prod.snd_sub]
  ring

lemma sq_seg (x y : ℝ × ℝ) (t c : ℝ) :
    (x + t • (y - x)).1 ^ 2 + (x + t • (y - x)).2 ^ 2 - c ^ 2 =
      ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) * (t * t) +
        (2 * (x.1 * (y.1 - x.1) + x.2 * (y.2 - x.2))) * t + (x.1 ^ 2 + x.2 ^ 2 - c ^ 2) := by
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul]
  ring

/-- The parameters at which the segment from x to y meets a seam. -/
def badSet (R A : Finset ℝ) (x y : ℝ × ℝ) : Set ℝ :=
  (⋃ c ∈ (R : Set ℝ), {t : ℝ | ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) * (t * t) +
    (2 * (x.1 * (y.1 - x.1) + x.2 * (y.2 - x.2))) * t + (x.1 ^ 2 + x.2 ^ 2 - c ^ 2) = 0}) ∪
  (⋃ b ∈ (A : Set ℝ), {t : ℝ | lineF b x + t * lineF b (y - x) = 0})

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology F]

/-- A segment not contained in a seam line. -/
theorem generic_bound {G : ℝ × ℝ → F} {S : Set (ℝ × ℝ)} {L : ℝ} (hS : Convex ℝ S) (hL : 0 ≤ L)
    (hG : Continuous G) (R A : Finset ℝ)
    (hd : ∀ u ∈ S, Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
      (∀ b ∈ A, lineF b u ≠ 0) → DifferentiableAt ℝ G u ∧ ‖fderiv ℝ G u‖ ≤ L)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hgen : ∀ b ∈ A, ¬(lineF b x = 0 ∧ lineF b (y - x) = 0)) :
    ‖G y - G x‖ ≤ L * ‖y - x‖ := by
  have hα : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 ≠ 0 := by
    intro h
    apply hxy
    have h1 : y.1 - x.1 = 0 := by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)]
    have h2 : y.2 - x.2 = 0 := by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)]
    exact Prod.ext (by linarith) (by linarith)
  have hSc : (badSet R A x y).Countable :=
    (Set.Countable.biUnion R.countable_toSet fun c _ => (quad_finite hα).countable).union
      (Set.Countable.biUnion A.countable_toSet fun b hb => (affine_finite (hgen b hb)).countable)
  refine norm_sub_le_segment_off_countable hL hSc
    (hG.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn ?_
  intro t ht
  have hP : x + t • (y - x) ∈ S := hS.add_smul_sub_mem hx hy ⟨ht.1.1.le, ht.1.2.le⟩
  refine hd _ hP ?_ ?_
  · intro hc
    apply ht.2
    refine Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hc) ?_)
    show _ = 0
    rw [← sq_seg x y t]
    have h0 : 0 ≤ (x + t • (y - x)).1 ^ 2 + (x + t • (y - x)).2 ^ 2 := by positivity
    rw [Real.sq_sqrt h0, sub_self]
  · intro b hb hz
    apply ht.2
    refine Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hb) ?_)
    show lineF b x + t * lineF b (y - x) = 0
    rw [← lineF_seg]
    exact hz


/-- **Lipschitz on a convex set from a derivative bound off the seams.** S convex and containing the circle of
radius |c| > 0 about 0. -/
theorem lipschitzOn_of_seams {G : ℝ × ℝ → F} {S : Set (ℝ × ℝ)} {L : NNReal} (hS : Convex ℝ S)
    {c : ℝ} (hc : c ≠ 0) (hcS : ∀ θ : ℝ, (c * Real.cos θ, c * Real.sin θ) ∈ S) (hG : Continuous G)
    (R A : Finset ℝ)
    (hd : ∀ u ∈ S, Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
      (∀ b ∈ A, lineF b u ≠ 0) → DifferentiableAt ℝ G u ∧ ‖fderiv ℝ G u‖ ≤ L) :
    LipschitzOnWith L G S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (G x), norm_sub_rev x]
  by_cases hxy : x = y
  · subst hxy
    simp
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
  let w : ℝ × ℝ := (c * Real.cos θ, c * Real.sin θ)
  have hw : w ∈ S := hcS θ
  have hwl : ∀ b ∈ A, lineF b w ≠ 0 := fun b hb => by
    have e : lineF b w = c * Real.sin (b - θ) := by
      show c * Real.cos θ * Real.sin b - c * Real.sin θ * Real.cos b = _
      rw [Real.sin_sub]
      ring
    rw [e]
    exact mul_ne_zero hc (hθ b hb)
  -- the finitely many ε at which the moved segment lies in a seam line
  set E : Set ℝ := ⋃ b ∈ (A : Set ℝ), {ε : ℝ | lineF b x + ε * lineF b (w - x) = 0} with hE
  have hEf : E.Finite := Set.Finite.biUnion A.finite_toSet fun b hb => affine_finite fun h => by
    apply hwl b hb
    have := lineF_sub b w x
    rw [h.1, h.2] at this
    linarith
  have hEv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 ∧ ε ∉ E := by
    have h1 : (E \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
      (hEf.subset diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε h0 hE1 h1'
    refine ⟨⟨h0, h1'⟩, fun hm => hE1 ⟨hm, ?_⟩⟩
    exact ne_of_gt h0
  have hline : Continuous fun ε : ℝ => (y + ε • (w - y), x + ε • (w - x)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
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

/-- The closed Euclidean disc of radius ρ about 0. -/
def disc (ρ : ℝ) : Set (ℝ × ℝ) := {u | Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ≤ ρ}

lemma convex_disc {ρ : ℝ} (hρ : 0 ≤ ρ) : Convex ℝ (disc ρ) := by
  intro x hx y hy a b ha hb hab
  simp only [disc, mem_setOf_eq, Real.sqrt_le_left hρ] at hx hy ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]

/-- **Lipschitz on the closed Euclidean disc from a derivative bound off the seams.** -/
theorem lipschitzOn_disc_of_seams {G : ℝ × ℝ → F} {ρ : ℝ} {L : NNReal} (hρ : 0 < ρ) (hG : Continuous G)
    (R A : Finset ℝ)
    (hd : ∀ u ∈ disc ρ, Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R →
      (∀ b ∈ A, lineF b u ≠ 0) → DifferentiableAt ℝ G u ∧ ‖fderiv ℝ G u‖ ≤ L) :
    LipschitzOnWith L G (disc ρ) := by
  refine lipschitzOn_of_seams (convex_disc hρ.le) (c := ρ / 2) (by positivity) (fun θ => ?_) hG R A hd
  show Real.sqrt ((ρ / 2 * Real.cos θ) ^ 2 + (ρ / 2 * Real.sin θ) ^ 2) ≤ ρ
  have e : (ρ / 2 * Real.cos θ) ^ 2 + (ρ / 2 * Real.sin θ) ^ 2 = (ρ / 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [e, Real.sqrt_sq (by positivity)]
  linarith

end Karman.Wake.Seam

#print axioms Karman.Wake.Seam.generic_bound
#print axioms Karman.Wake.Seam.lipschitzOn_of_seams
#print axioms Karman.Wake.Seam.lipschitzOn_disc_of_seams
