import Karman.BaseExtra

/-!
# The Euclidean norm of a base-velocity difference in polar coordinates

Off the circle r = 1 and the axis x₂ = 0, the complex base velocity is C(z)(x) = ∇^⊥Ψ_z − e₁ with
Ψ_z = x₂ ± p_z(log r, θ) (`baseStreamC_local`). For two parameters z, w the Euclidean norm of the complex 2-vector
C(w)(x) − C(z)(x) is r⁻¹ (|∂_ξ Δp|² + |∂_θ Δp|²)^{1/2}, Δp = p_w − p_z, at (ξ, θ) = (log r, θ(x)), in both half planes.
This turns a bound on the polar partial derivatives of the stream (e.g. the order-0/1 exterior estimate of
`../karman/notes/rigour/base.md`, "Change of base over the parameter disc") into the Cartesian bound that
`BaseChangeCertified` states.
-/

namespace Karman.Wake
open Real Filter Set MeasureTheory Metric Karman.Wake.BaseBound Karman.BaseC
open scoped Topology

/-- The rotation identity: for a real-linear D : ℝ² → ℂ, |D(a,b)|² + |D(−b,a)|² = (a² + b²)(|D e₁|² + |D e₂|²). -/
lemma rot_sq_clm (D : ℝ × ℝ →L[ℝ] ℂ) (a b : ℝ) :
    ‖D (a, b)‖ ^ 2 + ‖D (-b, a)‖ ^ 2 = (a ^ 2 + b ^ 2) * (‖D (1, 0)‖ ^ 2 + ‖D (0, 1)‖ ^ 2) := by
  have e1 : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have e2 : ((-b, a) : ℝ × ℝ) = (-b) • ((1 : ℝ), (0 : ℝ)) + a • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e1, e2, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  set P := D (1, 0)
  set Q := D (0, 1)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The chart derivative applied to the two unit vectors: (u.re, u.im) and (−u.im, u.re), u = 1/x as a complex
number (upper chart); (u.re, −u.im) and (−u.im, −u.re) (lower chart). -/
lemma chartD_e10 (x : Point) :
    chartD x (1, 0) = (((Complex.equivRealProdCLM.symm x)⁻¹).re, ((Complex.equivRealProdCLM.symm x)⁻¹).im) := by
  simp [chartD, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply]

lemma chartD_e01 (x : Point) :
    chartD x (0, 1) = (-((Complex.equivRealProdCLM.symm x)⁻¹).im, ((Complex.equivRealProdCLM.symm x)⁻¹).re) := by
  simp [chartD, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply]

lemma chartDL_eq (x e : Point) : chartDL x e = ((chartD x e).1, -(chartD x e).2) := by
  simp only [chartDL, chartD, ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.equivRealProdCLM_apply, Complex.conj_re, Complex.conj_im]

lemma chartDL_e10 (x : Point) :
    chartDL x (1, 0) = (((Complex.equivRealProdCLM.symm x)⁻¹).re, -((Complex.equivRealProdCLM.symm x)⁻¹).im) := by
  rw [chartDL_eq, chartD_e10]

lemma chartDL_e01 (x : Point) :
    chartDL x (0, 1) = (-((Complex.equivRealProdCLM.symm x)⁻¹).im, -((Complex.equivRealProdCLM.symm x)⁻¹).re) := by
  rw [chartDL_eq, chartD_e01]

lemma inv_symm_sq (x : Point) :
    ((Complex.equivRealProdCLM.symm x)⁻¹).re ^ 2 + ((Complex.equivRealProdCLM.symm x)⁻¹).im ^ 2 =
      (radius x)⁻¹ ^ 2 := by
  have h : ((Complex.equivRealProdCLM.symm x)⁻¹).re ^ 2 + ((Complex.equivRealProdCLM.symm x)⁻¹).im ^ 2 =
      ‖(Complex.equivRealProdCLM.symm x)⁻¹‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h, norm_inv, norm_symm_eq_radius]

/-- The chart rotation identity in either half plane. -/
lemma chartDS_sq (D : ℝ × ℝ →L[ℝ] ℂ) (x : Point) :
    ‖D (chartDS x (0, 1))‖ ^ 2 + ‖D (chartDS x (1, 0))‖ ^ 2 =
      (radius x)⁻¹ ^ 2 * (‖D (1, 0)‖ ^ 2 + ‖D (0, 1)‖ ^ 2) := by
  set u := (Complex.equivRealProdCLM.symm x)⁻¹
  have hu := inv_symm_sq x
  unfold chartDS
  split_ifs with h
  · rw [chartDL_e01, chartDL_e10]
    have hneg : ((-u.im, -u.re) : ℝ × ℝ) = -((u.im, u.re) : ℝ × ℝ) := by ext <;> simp
    rw [hneg, map_neg, norm_neg, add_comm]
    have := rot_sq_clm D u.re (-u.im)
    rw [neg_neg] at this
    rw [this, ← hu]; ring
  · rw [chartD_e01, chartD_e10, add_comm, rot_sq_clm D u.re u.im, ← hu]

/-- **The polar form of a base-velocity difference.** Off r = 1 and x₂ = 0, if both streams p_z, p_w are
differentiable at q = (log r, θ(x)), then
vnorm(C(w)(x) − C(z)(x)) = r⁻¹ (|ΔD e₁|² + |ΔD e₂|²)^{1/2}, ΔD = Dp_w(q) − Dp_z(q). -/
theorem vnorm_baseFlowC_sub_polar {z w : ℂ} {x : Point} (hr : 1 < radius x) (hy : x.2 ≠ 0)
    (hdz : DifferentiableAt ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Real.log (radius x), polarAngle x))
    (hdw : DifferentiableAt ℝ (fun q : ℝ × ℝ => matchedC w q.1 q.2) (Real.log (radius x), polarAngle x)) :
    vnorm (fun k => Base.baseFlowC w x k - Base.baseFlowC z x k) =
      (radius x)⁻¹ * Real.sqrt
        (‖(fderiv ℝ (fun q : ℝ × ℝ => matchedC w q.1 q.2) (Real.log (radius x), polarAngle x) -
            fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Real.log (radius x), polarAngle x)) (1, 0)‖ ^ 2 +
         ‖(fderiv ℝ (fun q : ℝ × ℝ => matchedC w q.1 q.2) (Real.log (radius x), polarAngle x) -
            fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Real.log (radius x), polarAngle x)) (0, 1)‖ ^ 2) := by
  obtain ⟨hs, hΦ, hΦx, -, -, hlocw⟩ := baseStreamC_local w hr hy
  obtain ⟨-, -, -, -, -, hlocz⟩ := baseStreamC_local z hr hy
  have Ew := baseFlowC_of_local (sgnS x) hΦ (by rw [hΦx]; exact hdw) hlocw
  have Ez := baseFlowC_of_local (sgnS x) hΦ (by rw [hΦx]; exact hdz) hlocz
  rw [hΦx] at Ew Ez
  set D := fderiv ℝ (fun q : ℝ × ℝ => matchedC w q.1 q.2) (Real.log (radius x), polarAngle x) -
    fderiv ℝ (fun q : ℝ × ℝ => matchedC z q.1 q.2) (Real.log (radius x), polarAngle x) with hD
  have h0 : Base.baseFlowC w x 0 - Base.baseFlowC z x 0 = sgnS x * D (chartDS x (0, 1)) := by
    rw [Ew.1, Ez.1, hD, sub_apply]; ring
  have h1 : Base.baseFlowC w x 1 - Base.baseFlowC z x 1 = -(sgnS x * D (chartDS x (1, 0))) := by
    rw [Ew.2, Ez.2, hD, sub_apply]; ring
  unfold vnorm
  simp only
  rw [h0, h1, norm_neg, norm_mul, norm_mul, hs, one_mul, one_mul, chartDS_sq D x,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end Karman.Wake

#print axioms Karman.Wake.vnorm_baseFlowC_sub_polar
