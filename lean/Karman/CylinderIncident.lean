import Karman.PlaneEnergy
import Karman.IncMultipliers
import Karman.IncGrad
import Karman.IncMoment
import Karman.IncHigh
import Karman.IncLow
import Karman.IncPoint
import Karman.IncLThree
import Karman.IncRowJoin
import Karman.IncProfiles
import Karman.MeanWake

namespace Karman.Wake
open MeasureTheory Set
open scoped Real

namespace Incident

/-- The verified incident rows, ../karman/linear/runs/verified/mean-real.log:76–77 (pinned fb00dd7),
combined as in linear/tools/incscalar.py:74–75 (`MeanChain.meanP2`, `meanP4` are the same terms).
The earlier rows 8 and 9 of linear/runs/minc1.log and minc2.log were smaller and do not bound the
verified rows (notes/lean-paper-errors.md). -/
noncomputable def incP2 := incRoot ((4.642070304939e-05)^2 + (1.466925823788e-05)^2)
noncomputable def incP4 := incRoot (incRoot ((6.765802570495e-06)^4 + (6.461609060665e-07)^4))

end Incident
open Incident

/-- Derive the lift and incident estimates including the omitted multiplier.
The numeric premises are the tight tests of linear/tools/incscalar.py:55–94,
repo/certificates/short.log:137–141. The envelope and block premises are separate. -/
theorem cylinder_incident {Plane Inner : Type} [NormedAddCommGroup Plane] [InnerProductSpace ℝ Plane]
    [NormedAddCommGroup Inner] [NormedSpace ℝ Inner] (a c : Inner)
    (W l v U V : ℝ) (δ : Point → ℝ) (hl : 23.44 ≤ l) (hl' : l ≤ 23.49) (hv : 0 ≤ v) (hv' : v ≤ 0.00003467)
    (hIncH : (8.58:ℝ)^2 < 3.14159*23.44 ∧ incRoot (11*1.62^2/(4*8.58)) + 0.08 < 1.01)
    (hIncJ : 1 < 0.1461^2 * 2 * (23.44:ℝ) ∧
      (1600:ℝ)/6 < (∑ i ∈ Finset.range 30, (5.59:ℝ)^i / i.factorial) ∧
      1.62*0.1461*incRoot (6/80)*(1+incRoot 2/6) +
      1.6*0.1461*incRoot (2/(40*6)) + 2*0.052/23.44 + 4.4*incRoot (1/(40*6))/23.44 +
      0.1461 * incRoot ((1.62*incRoot ((0.25+5.59)/(3.14159*40)))^2 + 0.052^2) +
      0.08 < 0.255)
    (hIncD : incD*incD4^2 ≤ 0.000071^3 ∧ incD^4*incD4^2 ≤ (1.32e-8)^3)
    (hIncK : incK < 0.732)
    (hIncA : incRoot ((incA1 (incS1 incP2) (incS2 incP4))^2 +
      (incA2 (incS1 incP2) (incS2 incP4))^2) < 2.5e-7)
    (hIncG : incS2 incP4 * incRoot 2/2 + 23.49*incRoot (0.052^2+0.00016^2)*2.5e-7 < 3.2e-7)
    (data : ∃ (B C F G : Plane →L[ℝ] Plane) (X Y f₁ f₂ : Plane)
        (S₁ S₂ j z w k : ℝ) (Q : ℂ → ℝ)
        (u₀ u₁ u₂ u₃ : Inner) (p₀ d₁ d₂ : ℝ),
        (∀ᵐ t ∂dx, 0 ≤ δ t) ∧ Integrable (fun t => δ t ^ 2) dx ∧
        Integrable (fun t => δ t ^ 4) dx ∧
        (∀ᵐ z ∂volume, 0 ≤ Q z) ∧ Integrable (fun z => (‖z‖^2+0.186^2) * Q z ^ 2) ∧
        (∫ z, (‖z‖^2+0.186^2) * Q z ^ 2) ≤ v^2 ∧ k^4 = (∫ z, Q z ^ (4/3:ℝ)) ^ 3 ∧
        0 ≤ z ∧ 0 ≤ w ∧ 0 ≤ j ∧ S₁ ≤ l/√2 * (incP2*z+w/2) ∧
        S₂ ≤ l/√2 * (incP4*j+j^2/2) ∧ 0 ≤ k ∧ j^2 ≤ 1/(2*π) * k^2 ∧
        (∫ t, δ t ^ 2 ∂dx) ≤ (v/0.186)^2 ∧ (∫ t, δ t ^ 4 ∂dx) ≤ j^4 ∧
        z^6 = (∫ t, δ t ^ 3 ∂dx)^2 ∧ w^6 = (∫ t, δ t ^ (12/5:ℝ) ∂dx)^5 ∧
        X = f₁ + B X + C Y ∧ Y = f₂ + F X + G Y ∧ 0 ≤ S₂ ∧
        0 ≤ S₁ ∧ 0 ≤ U ∧ 0 ≤ V ∧ U^2 ≤ ‖X‖^2+‖Y‖^2 ∧
        W^2 ≤ V^2 + 0.186^2*U^2 ∧ 0 ≤ p₀ ∧ p₀ ≤ 2*U ∧ ‖a‖ ≤ V ∧ c = u₀+u₁+u₂+u₃ ∧
        ‖u₀‖ ≤ ‖a‖ ∧ ‖u₁‖ ≤ d₁*U ∧ ‖u₂‖ ≤ d₁*U ∧ ‖u₃‖ ≤ d₂*p₀ ∧
        (∀ D F : ℝ, (∀ r : ℝ, 1 ≤ r → r ≤ 2 →
          let s := -30*(r-1)^2*(2-r)^2
          let t := -60*(r-1)*(2-r)*(3-2*r)
          |s| ≤ D ∧ √(t^2+(s/r)^2) ≤ F) → d₁ ≤ D ∧ d₂ ≤ F) ∧
        ∃ (a b c d D H J L : ℝ) (f g h : ℝ → ℝ → ℝ) (t t₂ : ℝ → ℝ)
        (W₁ W₂ : Point → ℝ),
        (a^3 ≤ ∫ r in Ioi (1599:ℝ), t r) ∧
        (b^3 ≤ ∫ r in Ioi (1599:ℝ), ∫ θ : ℝ, r * f r θ ^ 3) ∧
        (c^3 ≤ (∫ s in Ioi (0:ℝ), ∫ θ : ℝ, (1600+s) * g (1600+s) θ ^ 3) +
      (∫ r in Ioc (1599:ℝ) 1600, ∫ θ : ℝ, r * h r θ ^ 3)) ∧
        (∀ r ∈ Ioi (1599:ℝ), 0 ≤ t r ∧ t r ≤ 2*π/r^2) ∧
        (∀ r ∈ Ioi (1599:ℝ), ∀ θ, 0 ≤ f r θ ∧ (π < |θ| → f r θ = 0) ∧
      f r θ ≤ 1 / (r * √(1 + 2 * polarY l r θ ^ 2))) ∧
        (∀ r ∈ Ioi (1600:ℝ), ∀ θ, 0 ≤ g r θ ∧
      (¬ (|θ| ≤ π ∧ r * Real.cos θ ≤ 1600) → g r θ = 0) ∧ g r θ ≤ Real.exp (-((polarY l r θ) ^ 2)) / √r) ∧
        (∀ r ∈ Ioc (1599:ℝ) 1600, ∀ θ, 0 ≤ h r θ ∧ (π < |θ| → h r θ = 0) ∧
      h r θ ≤ Real.exp (-((polarY l (3200-r) θ) ^ 2)) / √(3200-r)) ∧
        (binder_type% estimates in (inc_multipliers l d H J hl W₁)) ∧
        (D ≤ d + 0.26 * (0.230 * a + 3.42 * b + 1.94 * c)) ∧
        (∀ z, ∃ r e b x y x' y' : ℝ, 1599 ≤ r ∧ e ≤ 1 ∧ b ≤ 1 ∧
          |x| ≤ 1.94*e/√r+(0.230+3.42*b)/r ∧ |y| ≤ 0.246/r ∧
          |x'| ≤ 0.00122*b/√r ∧ |y'| ≤ 0.00090/r ∧ W₁ z = x+x' ∧ W₂ z = y+y') ∧
        (L^3 ≤ ∫ r in Ioi (1599:ℝ), t₂ r) ∧
        (∀ r ∈ Ioi (1599:ℝ), 0 ≤ t₂ r ∧ t₂ r ≤ 0.2469^3 * (2*π/r^2)) ∧
        0 ≤ L ∧
        (binder_type% ops in (inc_dual_rows B C F G X Y f₁ f₂ W₁ W₂ l D H J L S₁ S₂ U V))) :
    ‖a‖ ≤ 0.00000032 ∧ ‖c‖ ≤ 0.00000032 + 16.4*0.00000025 ∧ W ≤ 0.0000004 ∧
      0 ≤ U ∧ U ≤ 2.5e-7 ∧ V ≤ 3.2e-7 ∧
      Integrable (fun t => δ t ^ 2) dx ∧ Integrable (fun t => δ t ^ 4) dx ∧
      (∫ t, δ t ^ 2 ∂dx) ≤ incD^2 ∧ (∫ t, δ t ^ 4 ∂dx) ≤ incD4^4 := by
  obtain ⟨B,C,F,G,X,Y,f₁,f₂,S₁,S₂,j,z,w,k,Q,u₀,u₁,u₂,u₃,p₀,d₁,d₂,
    hδ,hA,hB,hQ,hI,hV,hF,hz,hw,hj,hS₁,hS₂,hk,hY,hd',hf',hz',hw',hx,hy,hS,
    hS',hu,hv₁,hvel,hplane,hp₀,hp',ha,hc,h₀,h₁,h₂,h₃,hsup,tail⟩ := data
  obtain ⟨a',b',c',d,D,H,J,L,f,g,h,t,t₂,W₁,W₂,ha',hb',hc',ht,hf,hg,hh,est,hD,
    hW,hL,ht₂,hL₀,ops⟩ := tail
  have hl₀ : 0 ≤ l := le_trans (by norm_num) hl
  have hp : 0 ≤ incP2 := (Real.sqrt_nonneg _).trans (sqrt_incRoot _)
  have hq : 0 ≤ incP4 := (Real.sqrt_nonneg _).trans (sqrt_incRoot _)
  obtain ⟨hs,hr⟩ := inc_moment δ Q l incP2 incP4 S₁ S₂ j z w k v hv hv' hδ hA hB hQ hI hV hF
    hl₀ hl' hp hq hz hw hj hS₁ hS₂ hk hY hd' hf' hz' hw' hIncD.1 hIncD.2

  have hpoint (x : Point) : |W₁ x| ≤ 0.052 ∧ |W₂ x| ≤ 0.00016 := by
    obtain ⟨r,e,b,X,Y,X',Y',hr,he,hb,hx,hy,hx',hy',h₁,h₂⟩ := hW x
    rw [h₁,h₂]
    have h' := inc_point r e b X Y X' Y' hr he hb hx hy hx' hy'
    exact ⟨h'.1,h'.2.1⟩
  obtain ⟨hd,hH,hJ⟩ := inc_multipliers l d H J hl W₁ (fun x => (hpoint x).1) est
  have hd₀ := mean_wake hl f g h t ha' hb' hc' ht hf hg hh hd hD
  obtain ⟨hf₁,hf₂,hb,hc',he,hf,hg,hgrad⟩ :=
    inc_dual_rows B C F G X Y f₁ f₂ W₁ W₂ l D H J L S₁ S₂ U V hl hS' hS hu hL₀
      (inc_lthree L t₂ hL ht₂) hpoint ops
  have hh' := inc_high l H hl hH hIncH.1 hIncH.2
  have hj' := inc_low l _ J hl rfl hIncJ.1 hIncJ.2.1 hJ hIncJ.2.2
  obtain ⟨hu',hv''⟩ := inc_row_join B C F G l D H J hl₀ hl' (hd₀.trans (by norm_num))
    hh' hj' hb hc' he hf hg X Y f₁ f₂ S₁ S₂ _ _ U V hx hy hs hr hS hl hf₁ hf₂ hu hv₁ hvel
    hgrad hIncK hIncA hIncG
  obtain ⟨hd₁,hd₂⟩ := inc_grad_sup d₁ d₂ hsup
  obtain ⟨h₁',h₂'⟩ := inc_grad a c u₀ u₁ u₂ u₃ U V p₀ d₁ d₂ hu hp₀ hp' hd₁ hd₂ ha hc h₀ h₁ h₂ h₃ hu' hv''
  have hfour := fourier_plane Q 0.186 0.00003467 k (by positivity) hQ hI
    (hV.trans (pow_le_pow_left₀ hv hv' 2)) hF
  have hj₄ : j ≤ incD4 := inc_root_fourth (K := 0.186) (V := 0.00003467)
    (by positivity) (by positivity) hk hY hfour
  have hvd : v / 0.186 ≤ incD := div_le_div_of_nonneg_right hv' (by positivity)
  exact ⟨h₁',h₂',plane_energy W U V hu hv₁ hplane hu' hv'',hu,hu'.le,hv''.le,hA,hB,
    hd'.trans (pow_le_pow_left₀ (by positivity) hvd 2),
    hf'.trans (pow_le_pow_left₀ hj hj₄ 4)⟩

#print axioms cylinder_incident
end Karman.Wake
