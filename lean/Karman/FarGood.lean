import Karman.FarEnvelope
import Karman.SeamBall

/-! # `FarEnvelope` from bounds at the good points

`notes/lean/envelope-plan.md`, "Knot lines". The envelope tests speak only where the spline is C², i.e. off finitely
many circles about 0 and lines through 0. Here: if at every such good point with r ≥ 16998 the base velocity
U = `centreField LC` is differentiable with ‖DU‖ ≤ 4.5·10⁻⁴ (operator norm for the sup norms of `Point` and `Idx → ℝ`)
and |U|² ≤ 1.1, then `FarEnvelope` holds at every point with r ≥ 17000 (`farEnvelope_of_good`).

* ‖DU(x)‖ ≤ 4.5·10⁻⁴ at every x with r ≥ 17000: `Seam.norm_fderiv_le_of_seams` on the ball of radius 1/2.
* strain form: −Σ E_ki z_k z_i = −Σ_k z_k (Mz)_k ≤ ‖M‖·max|z_k|·Σ|z_k| ≤ 1.25‖M‖|z|² ≤ 7·10⁻⁴|z|².
* curl: |M(e₀)₁ − M(e₁)₀| ≤ 2‖M‖ ≤ 9·10⁻⁴ ≤ .002.
* |U|² ≤ 1.1: U is continuous and the good points are dense (`exists_good`).
-/

noncomputable section
namespace Karman.Wake
open Metric Set Filter VK VK.DriftStrain
open scoped Topology

/-- Every ball has a point off finitely many circles about 0 and lines through 0. -/
lemma exists_good (x : Point) {ε : ℝ} (hε : 0 < ε) (R A : Finset ℝ) :
    ∃ w ∈ ball x ε, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ∉ R ∧ ∀ b ∈ A, Seam.lineF b w ≠ 0 := by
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
  set c := Real.cos θ
  set s := Real.sin θ
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ
  set v : Point := (c, s)
  have hv : ∀ b ∈ A, Seam.lineF b v = Real.sin (b - θ) := fun b _ => by
    show c * Real.sin b - s * Real.cos b = _
    rw [Real.sin_sub]; ring
  set E1 : Set ℝ := ⋃ b ∈ (A : Set ℝ), {t : ℝ | Seam.lineF b x + t * Seam.lineF b v = 0}
  set E2 : Set ℝ := ⋃ ρ ∈ (R : Set ℝ),
    {t : ℝ | 1 * (t * t) + 2 * (x.1 * c + x.2 * s) * t + (x.1 ^ 2 + x.2 ^ 2 - ρ ^ 2) = 0}
  have hE1 : E1.Finite := Set.Finite.biUnion A.finite_toSet fun b hb => Seam.affine_finite fun h => by
    exact hθ b hb (by rw [← hv b hb]; exact h.2)
  have hE2 : E2.Finite := Set.Finite.biUnion R.finite_toSet fun ρ _ => Seam.quad_finite one_ne_zero
  obtain ⟨t, ht, htE⟩ := ((Set.Ioo_infinite hε).sdiff (hE1.union hE2)).nonempty
  have hlin : ∀ b, Seam.lineF b (x + t • v) = Seam.lineF b x + t * Seam.lineF b v := fun b => by
    simp only [Seam.lineF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  refine ⟨x + t • v, ?_, fun hm => htE (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hm) ?_)),
    fun b hb h0 => htE (Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hb) ?_))⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    have hv1 : ‖v‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one θ)
        (by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one θ)
    calc t * ‖v‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hv1 ht.1.le
      _ < ε := by linarith [ht.2]
  · show 1 * (t * t) + 2 * (x.1 * c + x.2 * s) * t + (x.1 ^ 2 + x.2 ^ 2 - _ ^ 2) = 0
    have hsq := Real.sq_sqrt (show 0 ≤ (x + t • v).1 ^ 2 + (x + t • v).2 ^ 2 by positivity)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hsq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hsq, hcs]
  · show Seam.lineF b x + t * Seam.lineF b v = 0
    rw [← hlin]; exact h0

/-- A point of the ball of radius 1/2 about x, r(x) ≥ 17000, has r ≥ 16998. -/
lemma radius_of_ball {x u : Point} (hx : 17000 ≤ radius x) (hu : u ∈ ball x (1 / 2)) : 16998 ≤ radius u := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hu
  obtain ⟨h1, h2⟩ := hu
  have hr2 : radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hx1 : |x.1| ≤ radius x := Real.abs_le_sqrt (by nlinarith)
  have hx2 : |x.2| ≤ radius x := Real.abs_le_sqrt (by nlinarith)
  have p1 : |x.1 * (u.1 - x.1)| ≤ radius x / 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg x.1, abs_nonneg (u.1 - x.1)]
  have p2 : |x.2 * (u.2 - x.2)| ≤ radius x / 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg x.2, abs_nonneg (u.2 - x.2)]
  have q1 := (abs_le.1 p1).1
  have q2 := (abs_le.1 p2).1
  have hu2 : (16998 : ℝ) ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
    nlinarith [sq_nonneg (u.1 - x.1), sq_nonneg (u.2 - x.2)]
  exact Real.le_sqrt_of_sq_le hu2

lemma norm_axis (i : Idx) : ‖axis i‖ = 1 := by
  fin_cases i <;> simp [axis, Prod.norm_def]

lemma max_mul_sum_le (a b : ℝ) : max |a| |b| * (|a| + |b|) ≤ 5 / 4 * (a ^ 2 + b ^ 2) := by
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h]
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - 2 * |b|), abs_nonneg a, abs_nonneg b, sq_nonneg (2 * |a| - |b|)]
  · rw [max_eq_left h]
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (|b| - 2 * |a|), abs_nonneg a, abs_nonneg b, sq_nonneg (2 * |b| - |a|)]

/-- **`FarEnvelope` from bounds at the good points.** -/
theorem farEnvelope_of_good (R A : Finset ℝ)
    (h : ∀ u : Point, 16998 ≤ radius u → Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R → (∀ b ∈ A, Seam.lineF b u ≠ 0) →
      DifferentiableAt ℝ (centreField LC) u ∧ ‖fderiv ℝ (centreField LC) u‖ ≤ 0.00045 ∧
      centreField LC u 0 ^ 2 + centreField LC u 1 ^ 2 ≤ 1.1) :
    FarEnvelope := by
  intro x hx
  set M := fderiv ℝ (centreField LC) x
  have hM : ‖M‖ ≤ 0.00045 := by
    have := Seam.norm_fderiv_le_of_seams (L := Real.toNNReal 0.00045) x (by norm_num : (0 : ℝ) < 1 / 2)
      LowCells.centreField_cont R A (fun u hu hR hA => by
        obtain ⟨h1, h2, -⟩ := h u (radius_of_ball hx hu) hR hA
        exact ⟨h1, by rw [Real.coe_toNNReal _ (by norm_num)]; exact h2⟩)
    rwa [Real.coe_toNNReal _ (by norm_num)] at this
  have hent : ∀ i k : Idx, |M (axis i) k| ≤ 0.00045 := fun i k =>
    calc |M (axis i) k| = ‖M (axis i) k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖M (axis i)‖ := norm_le_pi_norm _ k
      _ ≤ ‖M‖ * ‖axis i‖ := M.le_opNorm _
      _ ≤ 0.00045 := by rw [norm_axis, mul_one]; exact hM
  refine ⟨fun z => ?_, ?_, ?_⟩
  · -- the strain form
    set zp : Point := (z 0, z 1)
    have hzp : zp = z 0 • axis 0 + z 1 • axis 1 := by
      ext <;> simp [zp, axis]
    have hMz : ∀ k, M zp k = z 0 * M (axis 0) k + z 1 * M (axis 1) k := fun k => by
      rw [hzp, map_add, map_smul, map_smul]; simp
    have hb : ∀ k, |M zp k| ≤ 0.00045 * max |z 0| |z 1| := fun k =>
      calc |M zp k| = ‖M zp k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖M zp‖ := norm_le_pi_norm _ k
        _ ≤ ‖M‖ * ‖zp‖ := M.le_opNorm _
        _ ≤ 0.00045 * max |z 0| |z 1| := by
          rw [show ‖zp‖ = max |z 0| |z 1| by simp [zp, Prod.norm_def]]
          exact mul_le_mul_of_nonneg_right hM (le_max_of_le_left (abs_nonneg _))
    have hsum : ∑ k : Idx, ∑ i : Idx, strain (centreField LC) x k i * z k * z i =
        z 0 * M zp 0 + z 1 * M zp 1 := by
      simp only [Fin.sum_univ_two, strain, partialD, hMz]
      change (M (axis 0) 0 + M (axis 0) 0) / 2 * z 0 * z 0 + (M (axis 1) 0 + M (axis 0) 1) / 2 * z 0 * z 1 +
        ((M (axis 0) 1 + M (axis 1) 0) / 2 * z 1 * z 0 + (M (axis 1) 1 + M (axis 1) 1) / 2 * z 1 * z 1) = _
      ring
    rw [hsum, Fin.sum_univ_two]
    have e0 : -(z 0 * M zp 0) ≤ |z 0| * (0.00045 * max |z 0| |z 1|) :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb 0) (abs_nonneg _))
    have e1 : -(z 1 * M zp 1) ≤ |z 1| * (0.00045 * max |z 0| |z 1|) :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb 1) (abs_nonneg _))
    have hq := max_mul_sum_le (z 0) (z 1)
    nlinarith [hq, e0, e1]
  · -- the curl
    have h1 := hent 0 1
    have h0 := hent 1 0
    show |partialD 0 (centreField LC) x 1 - partialD 1 (centreField LC) x 0| ≤ 0.002
    simp only [partialD]
    rw [abs_le] at h0 h1 ⊢
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · -- |U|² by density of the good points and continuity
    have hcl : IsClosed {u : Point | centreField LC u 0 ^ 2 + centreField LC u 1 ^ 2 ≤ 1.1} :=
      isClosed_le (((continuous_apply 0).comp LowCells.centreField_cont).pow 2 |>.add
        (((continuous_apply 1).comp LowCells.centreField_cont).pow 2)) continuous_const
    set S : Set Point := {u : Point | 16998 ≤ radius u ∧
      Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∉ R ∧ ∀ b ∈ A, Seam.lineF b u ≠ 0} with hS
    have hsub : S ⊆ {u : Point | centreField LC u 0 ^ 2 + centreField LC u 1 ^ 2 ≤ 1.1} :=
      fun u hu => (h u hu.1 hu.2.1 hu.2.2).2.2
    have hxS : x ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hw, hwR, hwA⟩ := exists_good x (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)) R A
      refine ⟨w, ⟨radius_of_ball hx (ball_subset_ball (min_le_right _ _) hw), hwR, hwA⟩, ?_⟩
      rw [dist_comm]
      exact lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _)
    exact hcl.closure_subset_iff.2 hsub hxS

end Karman.Wake

#print axioms Karman.Wake.farEnvelope_of_good
