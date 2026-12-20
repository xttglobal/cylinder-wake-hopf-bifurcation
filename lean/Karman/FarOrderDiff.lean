import Karman.FarOrder01

/-!
# Joint differentiability of the order-0/1 exterior stream

`order01C z` is differentiable as a function of q = (ξ, θ) at every point, and its derivative applied to (1, 0) and
(0, 1) is `d01ξ`, `d01θ` (FarOrder01). Together with `tameH_exterior` this makes the z-holomorphy of the partials
of `rest01C = exteriorC − order01C` available for the Cauchy step of the far assembly
(`notes/lean/far-assembly-spec.md`).
-/

noncomputable section
namespace Karman.BaseC
open Real Karman.Wake.Base Karman.Wake.BaseBound

/-- A derivative applied to (1, 0) is the partial derivative in the first variable. -/
lemma fderiv_e10_of_hasDerivAt {F : ℝ × ℝ → ℂ} {q : ℝ × ℝ} {d : ℂ} (hF : DifferentiableAt ℝ F q)
    (h : HasDerivAt (fun ξ => F (ξ, q.2)) d q.1) : fderiv ℝ F q (1, 0) = d := by
  have hl : HasDerivAt (fun ξ : ℝ => (ξ, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hc := hF.hasFDerivAt.comp_hasDerivAt (x := q.1) (by simpa using hl)
  exact hc.unique h

/-- A derivative applied to (0, 1) is the partial derivative in the second variable. -/
lemma fderiv_e01_of_hasDerivAt {F : ℝ × ℝ → ℂ} {q : ℝ × ℝ} {d : ℂ} (hF : DifferentiableAt ℝ F q)
    (h : HasDerivAt (fun θ => F (q.1, θ)) d q.2) : fderiv ℝ F q (0, 1) = d := by
  have hl : HasDerivAt (fun θ : ℝ => (q.1, θ)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hc := hF.hasFDerivAt.comp_hasDerivAt (x := q.2) (by simpa using hl)
  exact hc.unique h

lemma differentiableAt_ofReal_comp {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) :
    DifferentiableAt ℝ (fun p => ((f p : ℝ) : ℂ)) q :=
  Complex.ofRealCLM.differentiableAt.comp q hf

lemma differentiableAt_cut01 (q : ℝ × ℝ) : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((cut01 p.2 : ℝ) : ℂ)) q :=
  (hasDerivAt_cut01C q.2).differentiableAt.comp q differentiableAt_snd

lemma differentiableAt_t01 (q : ℝ × ℝ) : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((t01 p.1 : ℝ) : ℂ)) q :=
  (hasDerivAt_t01C q.1).differentiableAt.comp q differentiableAt_fst

lemma differentiableAt_y01 (z : ℂ) (q : ℝ × ℝ) : DifferentiableAt ℝ (fun p : ℝ × ℝ => y01 z p.1 p.2) q := by
  have e : (fun p : ℝ × ℝ => y01 z p.1 p.2) =
      fun p : ℝ × ℝ => sqrtC z / 2 * ((p.2 * Real.exp (p.1 / 2) : ℝ) : ℂ) := by
    funext p
    unfold y01 t01
    have h : (Real.exp (-p.1 / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h2 : (Real.exp (p.1 / 2) : ℂ) * (Real.exp (-p.1 / 2) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show p.1 / 2 + -p.1 / 2 = 0 by ring, Real.exp_zero,
        Complex.ofReal_one]
    rw [Complex.ofReal_mul, div_eq_iff (mul_ne_zero two_ne_zero h)]
    linear_combination (-(sqrtC z * (p.2 : ℂ))) * h2
  rw [e]
  exact (differentiableAt_ofReal_comp (by fun_prop)).const_mul _

lemma differentiableAt_comp_y01 {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => g (y01 z p.1 p.2)) q :=
  ((hg (y01 z q.1 q.2)).restrictScalars ℝ).comp q (differentiableAt_y01 z q)

/-- **`order01C z` is differentiable in (ξ, θ) at every point.** -/
theorem differentiableAt_order01 (z : ℂ) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => order01C z p.1 p.2) q := by
  have hw0 : Differentiable ℂ (w0C z) := fun y => (hasDerivAt_w0C z y).differentiableAt
  have hw1 : Differentiable ℂ (w1C z) := fun y => (hasDerivAt_w1C z y).differentiableAt
  have h0 : DifferentiableAt ℝ (fun p : ℝ × ℝ => h0C z p.2) q := by
    unfold h0C
    have : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((1 - p.2 / π : ℝ) : ℂ)) q :=
      differentiableAt_ofReal_comp (by fun_prop)
    simp only [div_eq_mul_inv]
    exact (this.const_mul (fluxC z)).mul_const _
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => h1C z p.2) q := by
    unfold h1C
    have : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((Real.cos (p.2 / 2) : ℝ) : ℂ)) q :=
      differentiableAt_ofReal_comp (by fun_prop)
    exact this.const_mul _
  unfold order01C
  exact (h0.add ((differentiableAt_t01 q).mul h1)).add ((differentiableAt_cut01 q).mul
    ((differentiableAt_comp_y01 hw0 z q).add ((differentiableAt_t01 q).mul (differentiableAt_comp_y01 hw1 z q))))

/-- The partials of `order01C z` through `fderiv`. -/
theorem fderiv_order01_e10 (z : ℂ) (q : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => order01C z p.1 p.2) q (1, 0) = d01ξ z q.1 q.2 :=
  fderiv_e10_of_hasDerivAt (differentiableAt_order01 z q) (hasDerivAt_order01_ξ z q.1 q.2)

theorem fderiv_order01_e01 (z : ℂ) (q : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => order01C z p.1 p.2) q (0, 1) = d01θ z q.1 q.2 :=
  fderiv_e01_of_hasDerivAt (differentiableAt_order01 z q) (hasDerivAt_order01_θ z q.1 q.2)

/-- z ↦ order01C z ξ θ is holomorphic on Re z > 0 (the same proof as FarBeyond's, kept here for the assembly). -/
theorem holo_order01 (ξ θ : ℝ) :
    DifferentiableOn ℂ (fun z => order01C z ξ θ) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero (ne_zero_of_re_pos hz')
  have p0 : DifferentiableAt ℂ (fun z => h0C z θ) z :=
    ((differentiable_fluxC z).mul_const _).div (differentiableAt_id.const_mul (2 : ℂ)) h2z
  have p1 : DifferentiableAt ℂ (fun z => (t01 ξ : ℂ) * h1C z θ) z :=
    (((differentiableAt_amplitudeC hz').neg.mul_const _).mul_const _).const_mul _
  have p2 : DifferentiableAt ℂ (fun z => (cut01 θ : ℂ) * (w0C z (y01 z ξ θ) + (t01 ξ : ℂ) * w1C z (y01 z ξ θ))) z :=
    ((da_w0C ξ θ hz').add ((da_w1C ξ θ hz').const_mul _)).const_mul _
  exact ((p0.add p1).add p2).differentiableWithinAt

/-- fderiv applied to v through the two partials. -/
lemma fderiv_apply_eq_partials (L : ℝ × ℝ →L[ℝ] ℂ) (v : ℝ × ℝ) :
    L v = (v.1 : ℂ) * L (1, 0) + (v.2 : ℂ) * L (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- The z-derivative structure of `order01C`: on Re z > 0, z ↦ D_q order01C(z)(q) v is holomorphic. -/
theorem differentiableOn_fderiv_order01 (q v : ℝ × ℝ) :
    DifferentiableOn ℂ (fun z => fderiv ℝ (fun p : ℝ × ℝ => order01C z p.1 p.2) q v) {z : ℂ | 0 < z.re} := by
  have e : (fun z => fderiv ℝ (fun p : ℝ × ℝ => order01C z p.1 p.2) q v) =
      fun z => (v.1 : ℂ) * d01ξ z q.1 q.2 + (v.2 : ℂ) * d01θ z q.1 q.2 := by
    funext z
    rw [fderiv_apply_eq_partials, fderiv_order01_e10, fderiv_order01_e01]
  rw [e]
  exact ((differentiableOn_d01ξ q.1 q.2).const_mul _).add ((differentiableOn_d01θ q.1 q.2).const_mul _)

/-- **The rest of the exterior stream is z-holomorphic with its partials, off finitely many lines.** On the disc
|z − λ_c| < R (0 < R < λ_c) and off finitely many lines ξ ∈ Kξ, θ ∈ Kθ of the strip: rest01C(z) is differentiable
in q, and z ↦ rest01C(z)(q), z ↦ D_q rest01C(z)(q) v are holomorphic. -/
theorem rest01_holo {R : ℝ} (hR : 0 < R) (hRl : R < center) :
    ∃ Kξ Kθ : Finset ℝ, ∀ q ∈ strip, q.1 ∉ Kξ → q.2 ∉ Kθ →
      (∀ z ∈ Metric.ball (center : ℂ) R, DifferentiableAt ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) q) ∧
      DifferentiableOn ℂ (fun z => rest01C z q.1 q.2) (Metric.ball (center : ℂ) R) ∧
      ∀ v, DifferentiableOn ℂ (fun z => fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) q v)
        (Metric.ball (center : ℂ) R) := by
  obtain ⟨Kξ, Kθ, C, -, hT⟩ := tameH_exterior hR hRl
  refine ⟨Kξ, Kθ, fun q hq h1 h2 => ?_⟩
  obtain ⟨hz, hD, hall⟩ := hT q hq h1 h2
  have hre : Metric.ball (center : ℂ) R ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz'
    have h0 : ‖z - (center : ℂ)‖ < R := by rw [← dist_eq_norm]; exact hz'
    have h := (Complex.abs_re_le_norm (z - center)).trans h0.le
    rw [Complex.sub_re, Complex.ofReal_re] at h
    show 0 < z.re
    linarith [(abs_le.1 h).1]
  have es : ∀ z, (fun p : ℝ × ℝ => rest01C z p.1 p.2) =
      fun p : ℝ × ℝ => exteriorC z p.1 p.2 - order01C z p.1 p.2 := by
    intro z; funext p; rw [exteriorC_split]; ring
  have hdiff : ∀ z ∈ Metric.ball (center : ℂ) R,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) q := by
    intro z hz'
    rw [es z]
    exact (hall z hz').1.sub (differentiableAt_order01 z q)
  refine ⟨hdiff, ?_, fun v => ?_⟩
  · have e : (fun z => rest01C z q.1 q.2) = fun z => exteriorC z q.1 q.2 - order01C z q.1 q.2 := by
      funext z; rw [exteriorC_split]; ring
    rw [e]
    exact hz.sub ((holo_order01 q.1 q.2).mono hre)
  · have e : ∀ z ∈ Metric.ball (center : ℂ) R,
        fderiv ℝ (fun p : ℝ × ℝ => rest01C z p.1 p.2) q v =
          fderiv ℝ (fun p : ℝ × ℝ => exteriorC z p.1 p.2) q v -
            fderiv ℝ (fun p : ℝ × ℝ => order01C z p.1 p.2) q v := by
      intro z hz'
      have hs : HasFDerivAt (fun p : ℝ × ℝ => exteriorC z p.1 p.2 - order01C z p.1 p.2)
          (fderiv ℝ (fun p : ℝ × ℝ => exteriorC z p.1 p.2) q -
            fderiv ℝ (fun p : ℝ × ℝ => order01C z p.1 p.2) q) q :=
        (hall z hz').1.hasFDerivAt.sub (differentiableAt_order01 z q).hasFDerivAt
      rw [es z, hs.fderiv]
      rfl
    exact ((hD v).sub ((differentiableOn_fderiv_order01 q v).mono hre)).congr e

end Karman.BaseC

#print axioms Karman.BaseC.differentiableAt_order01
#print axioms Karman.BaseC.fderiv_order01_e10
#print axioms Karman.BaseC.fderiv_order01_e01
#print axioms Karman.BaseC.rest01_holo
