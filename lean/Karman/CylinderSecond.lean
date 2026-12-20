import Karman.SecondSolve
import Karman.CylinderDouble
import Karman.OverlapFixed
import Karman.BinderType
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Karman.SecondBridge
import Karman.ShiftBand
import Karman.SecondForms
import Karman.FourierPlane

namespace Karman.Wake
open Set MeasureTheory

/-- Combine the Fourier estimates, the two tensor representations and the
curl identity with the measured products and residual comparisons. -/
theorem cylinder_second {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace F]
    (l ω : ℝ) (P Z x y : E) (H : ℂ) (U : F →L[ℂ] F)
    (mprod : Products) (record : DoubleData)
    (hl : l ∈ Ioo 23.4639607 23.4639762) (hw : ω ∈ Ioo 8.5560509 8.5560587) (hj : l ∈ J)
    (hInv : ∀ v, 0.0733 * ‖v‖ ≤ ‖U v‖)
    (hu : Function.Bijective U)
    (hv₀ : ‖x‖ ≤ Products.a) (hz₁ : ‖y‖ ≤ Products.b)
    (hDouble : pairNorm (record.center - Products.center) + record.rad +
        1.0011/0.0733*record.rh*record.rd < 3.922/10^9 ∧
      record.rh < 0.00003613 ∧ record.rd < 0.000006472 ∧ record.a 1 < 0.001249)
    (hOverlap : mprod.radius < 0.1161 / 1000000)
    (second :
      ∃ (h₀ d₀ : F) (B L : E →ₗ[ℝ] E →ₗ[ℝ] F)
        (a b : E → Point → ℂ) (c d : F → Point → ℂ),
        let n := fun v => fourthNorm (a v) (b v)
        let m := fun w => fourthNorm (c w) (d w)
        let T := secondOp l U
        let h := T.inverse (B (P+x) (P+x))
        H = inner ℂ (L (P+x) (Z+y)) h ∧
        (binder_type% data in (cylinder_double (G := G) record l ω (L P Z) h₀ d₀
          (B P P - T h₀) (L P Z - T.adjoint d₀))) ∧
        Real.sqrt (∫ t, density (a P) (b P) t ^ 2 ∂dx) ≤ mprod.pp ∧
        Real.sqrt (∫ t, density (a Z) (b Z) t ^ 2 ∂dx) ≤ mprod.zz ∧
        (∀ v, ∃ (f : ℝ) (D : ℂ → ℝ), 0 ≤ f ∧ n v ^ 2 ≤ 1 / (2*Real.pi) * f^2 ∧
          (∀ᵐ z ∂volume, 0 ≤ D z) ∧ Integrable (fun z => (‖z‖^2 + 0.186^2) * D z^2) ∧
          (∫ z, (‖z‖^2 + 0.186^2) * D z^2) ≤ ‖v‖^2 ∧ f^4 = (∫ z, D z ^ (4/3:ℝ))^3) ∧
        (∀ v, ∃ (f : ℝ) (D : ℂ → ℝ), 0 ≤ f ∧ m v ^ 2 ≤ 1 / (2*Real.pi) * f^2 ∧
          (∀ᵐ z ∂volume, 0 ≤ D z) ∧ Integrable (fun z => (‖z‖^2 + 0.373^2) * D z^2) ∧
          (∫ z, (‖z‖^2 + 0.373^2) * D z^2) ≤ ‖v‖^2 ∧ f^4 = (∫ z, D z ^ (4/3:ℝ))^3) ∧
        (∀ v, MemLp (a v) 4 dx ∧ MemLp (b v) 4 dx) ∧
        (∀ w, MemLp (c w) 4 dx ∧ MemLp (d w) 4 dx) ∧
        (∀ v w, ∃ (T : G) (S : F →ₗ[ℂ] G),
          ‖T‖ ^ 2 = (∫ t, 2 * (‖a v t*a w t-b v t*b w t‖^2 + ‖a v t*b w t+b v t*a w t‖^2) ∂dx) ∧
          (∀ z, 2 * ‖S z‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
          ∀ z, inner ℂ (B v w) z = ((↑(l/4:ℝ):ℂ) / 2) * inner ℂ T (S z)) ∧
        (∀ v w z, ∃ p q r s : G, inner ℂ (L v w) z = inner ℂ p q + inner ℂ r s ∧
          ‖p‖ ≤ ‖v‖ ∧ ‖r‖ ≤ ‖z‖ ∧
          ‖q‖^2 = (∫ t, ‖c z t * star (b w t) - d z t * star (a w t)‖ ^ 2 ∂dx) ∧
          ‖s‖^2 = (∫ t, ‖a v t*b w t-b v t*a w t‖^2 ∂dx)) ∧
        (∀ v w, ∃ (T : F → G) (S : G),
          (∀ z, ‖T z‖ ^ 2 = ∫ t, 2 * (‖star (a v t)*c z t-star (b v t)*d z t‖^2 +
            ‖star (a v t)*d z t+star (b v t)*c z t‖^2) ∂dx) ∧
          2 * ‖S‖ ^ 2 ≤ ‖w‖ ^ 2 ∧ ∀ z, ‖inner ℂ (L v w) z‖ = ‖inner ℂ (T z) S‖) ∧
        (binder_type% data in (overlap_fixed (G := G) l P Z x y h₀ d₀ B L mprod a b c d))) :
    ‖1000000 * H - ⟨-0.05024,-0.167052⟩‖ ≤ 0.1161 := by
  obtain ⟨h₀,d₀,B₂,L₂,a,b,c,d,hH,fixed,hpp₀,hzz₀,
    hen,hem,hE,hF,hB,hL,hT',mixed⟩ := second
  let T := secondOp l U
  let h := T.inverse (B₂ (P+x) (P+x))
  obtain ⟨hT,hsol⟩ := second_solve l U (B₂ (P+x) (P+x)) hj hu
  obtain ⟨hc,hp,hq,hd⟩ := cylinder_double (G := G) record l ω (L₂ P Z) h₀ d₀
    (B₂ P P - T h₀) (L₂ P Z - T.adjoint d₀) fixed hl hw
  let n := fun v => fourthNorm (a v) (b v)
  let m := fun w => fourthNorm (c w) (d w)
  let X := fun v => density (a v) (b v)
  let Y := fun w => density (c w) (d w)
  have hx₄ (v : E) := overlap_fourth (a v) (b v) (hE v).1 (hE v).2
  have hy₄ (w : F) := overlap_fourth (c w) (d w) (hF w).1 (hF w).2
  have hn (v : E) := (hx₄ v).1
  have hm (w : F) := (hy₄ w).1
  have hpp := overlap_root _ _ _ hpp₀
  have hzz := overlap_root _ _ _ hzz₀
  let q := L₂ P Z - T.adjoint d₀
  have hadj (w : F) : inner ℂ q w = inner ℂ (L₂ P Z) w - inner ℂ d₀ (T w) := by
    unfold q
    rw [inner_sub_left, T.adjoint_inner_left]
  have hn' (v : E) : n v ≤ Products.c₄ 0.186 * ‖v‖ := by
    obtain ⟨f,D,hf,hY,hD,hA,hv,hF⟩ := hen v
    have hK : (0 : ℝ) < 0.186 := by norm_num
    exact Products.fourth hK (norm_nonneg v) hf hY (fourier_plane D _ _ f hK hD hA hv hF)
  have hm' (v : F) : m v ≤ Products.c₄ 0.373 * ‖v‖ := by
    obtain ⟨f,D,hf,hY,hD,hA,hv,hF⟩ := hem v
    have hK : (0 : ℝ) < 0.373 := by norm_num
    exact Products.fourth hK (norm_nonneg v) hf hY (fourier_plane D _ _ f hK hD hA hv hF)
  obtain ⟨hB₂,hL₁,hL₂⟩ := second_forms l hl B₂ L₂ n m hn hm hn' hm' a b c d X Y
    (fun v => ⟨ae_of_all _ fun _ => rfl, (hx₄ v).2⟩)
    (fun w => ⟨ae_of_all _ fun _ => rfl, (hy₄ w).2⟩) hB hL hT'
  obtain ⟨u,v,r,s,hpos,hu,hr,hdB,hdL,hsmall⟩ :=
    overlap_fixed l P Z x y h₀ d₀ B₂ L₂ mprod a b c d mixed hl hv₀ hz₁
      (fun v => (hx₄ v).2.1) (fun w => (hy₄ w).2.1) (hn' x) hT'
  obtain ⟨f,D,hf,hY,hD,hA,hv,hF⟩ := hen x
  rw [hT] at hInv
  rw [hH]
  obtain ⟨hc₀,hrh,hrd,hdd⟩ := hDouble
  exact mprod.bridge record.center record.rad record.rh record.rd (record.a 1)
    hc₀ hrh hrd hdd hOverlap T h h₀ d₀ q B₂ L₂
    P Z x y n u v r s f (scale_second T hj hInv)
    hv₀ hz₁ hsol hadj hc hp hq hd hn hpp hzz hf hY
    (fourier_plane D _ _ f (by norm_num) hD hA hv hF) hB₂ hL₁ hL₂ hpos hu hr hdB hdL hsmall

#print axioms cylinder_second
end Karman.Wake
