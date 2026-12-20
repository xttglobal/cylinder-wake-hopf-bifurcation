import Karman.DoubleTransfer
import Karman.DoubleTransport
import Karman.DoubleCharged
import Karman.DoubleScalar
import Karman.DoublePrimal
import Karman.DoubleDual
import Karman.DoubleCross

namespace Karman.Wake

/-- Reconstruct the two quadratic residuals and the left scalar polynomial
of doublecheck.py:139–149,222–275. The columns in X are exact, V contains
the measured features. The adjoint-column pairing is only a control.
The two frequency contributions have the same signed real coefficient,
with their respective signs and imaginary units included in m and m'. -/
theorem cylinder_double {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (D : DoubleData) (l w : ℝ) (L h z x y : E)
    (data :
      ∃ (I : E →ₗᵢ[ℂ] G) (X V : Fin 10 → G) (f A U W A' U' W' m g v m' g' v' : E),
        let t : ℝ := 23.46396844
        let s := (t-LC)/H0
        let b := t • f
        X 0 = I h ∧ X 1 = I z ∧
        (∀ i, ‖V i‖ ≤ D.n i) ∧ (∀ i, ‖X i - V i‖ ≤ D.e i) ∧
        ‖inner ℂ (V 3) (V 0) - D.J 0‖ ≤ 1e-8 * D.n 0 * D.n 3 ∧
        ‖inner ℂ (V 1) (V 4) - D.J 2‖ ≤ 1e-8 * D.n 4 * D.n 1 ∧
        ‖inner ℂ (V 1) (V 5) - D.J 3‖ ≤ 1e-8 * D.n 5 * D.n 1 ∧
        ‖inner ℂ (V 1) (V 6) - D.J 4‖ ≤ 1e-8 * D.n 6 * D.n 1 ∧
        (∀ a, inner ℂ L a = inner ℂ (X 3) (I a)) ∧
        (∀ a, inner ℂ a (b - A - t • U - (t*s) • W) = inner ℂ (I a) (X 4)) ∧
        (∀ a, inner ℂ a (f - U - (s+t*(1/H0)) • W) = inner ℂ (I a) (X 5)) ∧
        (∀ a, inner ℂ a ((-(1/H0)) • W) = inner ℂ (I a) (X 6)) ∧
        (∀ a, inner ℂ a (L - A' - t • U' - (t*s) • W') = inner ℂ (I a) (X 7)) ∧
        (∀ a, inner ℂ a (0 - U' - (s+t*(1/H0)) • W') = inner ℂ (I a) (X 8)) ∧
        (∀ a, inner ℂ a ((-(1/H0)) • W') = inner ℂ (I a) (X 9)) ∧
        x - (b + (l-t) • f - A - l • U - (l*((l-LC)/H0)) • W) =
          (2*(w-8.55605483)) • m + g + v ∧
        y - (L - A' - l • U' - (l*((l-LC)/H0)) • W') =
          (2*(w-8.55605483)) • m' + g' + v' ∧
        ‖m‖ ≤ D.mh/0.373 ∧ ‖g‖ ≤ DoubleData.G₁ * D.inn 0 ∧ ‖v‖ ≤ DoubleData.G₂ * D.mh ∧
        ‖m'‖ ≤ D.md/0.373 ∧ ‖g'‖ ≤ DoubleData.G₁ * D.inn 1 / 0.373 ∧
        ‖v'‖ ≤ DoubleData.G₂ * D.a 1 / 0.373 ∧
        ‖inner ℂ z m‖ ≤ D.mh*D.md ∧ ‖inner ℂ z g‖ ≤ DoubleData.G₁ * D.inn 2)
    (hl : l ∈ Set.Ioo 23.4639607 23.4639762) (hw : w ∈ Set.Ioo 8.5560509 8.5560587) :
    ‖inner ℂ L h + inner ℂ z x - D.center‖ ≤ D.rad ∧
    ‖x‖ ≤ D.rh ∧ ‖y‖ ≤ D.rd ∧ ‖z‖ ≤ D.a 1 := by
  obtain ⟨I,X,V,f,A,U,W,A',U',W',m,g,v,m',g',v',hI,hZ,hn,he,h₀,h₂,h₃,h₄,
    hL,hu,hu₁,hu₂,hd,hd₁,hd₂,hx,hy,hm,hg,hv,hm',hg',hv',hz₁,hz₂⟩ := data
  obtain ⟨dl,dw,-,-⟩ := double_window l w hl hw
  have hz : ‖z‖ ≤ D.a 1 := by
    rw [← I.norm_map z, ← hZ]
    exact (norm_le_norm_add_norm_sub' _ (V 1)).trans (add_le_add (hn 1) (he 1))
  refine ⟨?_,?_,?_,hz⟩
  · have c₀ := double_charged D X V hn he 0 3 0 h₀
    have c₂ := double_charged D X V hn he 4 1 2 h₂
    have c₃ := double_charged D X V hn he 5 1 3 h₃
    have c₄ := double_charged D X V hn he 6 1 4 h₄
    rw [hI] at c₀
    rw [hZ] at c₂ c₃ c₄
    have hs := double_cross D L h z x _ m g v w dw hx hz₁ hz₂ hv hz
    rw [double_transport I h z L ((23.46396844:ℝ) • f) f A U W _ _ _ _ l hL hu hu₁ hu₂] at hs
    exact double_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dl c₀ c₂ c₃ c₄ hs
  · exact double_transfer D X V I hn he 4 5 6 x ((23.46396844:ℝ) • f) f A U W l D.ph
      dl hu hu₁ hu₂ (double_primal D _ _ m g v w dw hx hm hg hv)
  · refine double_transfer D X V I hn he 7 8 9 y L 0 A' U' W' l D.pd dl hd hd₁ hd₂ ?_
    rw [smul_zero, add_zero]
    exact double_dual D _ _ m' g' v' w dw hy hm' hg' hv'

#print axioms cylinder_double
end Karman.Wake
