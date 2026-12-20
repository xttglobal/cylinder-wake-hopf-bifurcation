import Karman.IncDenseTest
import Karman.IncSmoothSix
import Karman.IncFirstBlocks
import Karman.IncCompBound
import Karman.IncRotProduct
import Karman.IncVelocitySup
import Karman.IncSymbolEnergy
import Karman.IncSecondRow
import Karman.BinderType
import Karman.Statement

namespace Karman.Wake
open MeasureTheory
open scoped Real

/-- The two Fourier rows on a dense set of unit tests. The data about the
multiplication operators, Fourier transforms and test slices are explicit. -/
theorem inc_dual_rows {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B C F G : E →L[ℝ] E) (X Y f₁ f₂ : E) (W₁ W₂ : Point → ℝ)
    (l D H J L S₁ S₂ U V : ℝ) (hl : 23.44 ≤ l) (hs : 0 ≤ S₁) (ht : 0 ≤ S₂)
    (hu : 0 ≤ U) (hL : 0 ≤ L) (hL' : L ≤ 0.040)
    (hp : ∀ x, |W₁ x| ≤ 0.052 ∧ |W₂ x| ≤ 0.00016)
    (ops : ∃ (T RW RZ W Z N M P : E →L[ℝ] E) (r : E → Point → ℝ) (q : ℂ → ℝ) (R : ℝ),
      (∀ f, Integrable (fun t => r f t ^ 2)) ∧
      (∀ f, (∫ t, r f t ^ 2) = ‖f‖^2) ∧
      (∀ f, ∀ᵐ t ∂volume, r (W f) t = W₁ t * r f t) ∧
      (∀ f, ∀ᵐ t ∂volume, r (Z f) t = W₂ t * r f t) ∧
      ‖T‖ ≤ 2 ∧ ‖N‖ ≤ 1 ∧ ‖P‖ ≤ 1 ∧ ‖M‖ ≤ 1 ∧
      M.comp N = N.comp M ∧ P.comp N = N.comp P ∧
      ‖RW‖ ≤ H+D ∧ ‖RW.comp M‖ ≤ J+D ∧
      B = T.comp W + l • RZ ∧ C = -(T.comp Z) + l • RW ∧
      F = -(N.comp (M.comp W + P.comp Z)) ∧ G = -(N.comp (-(M.comp Z) + P.comp W)) ∧
      Integrable (fun k => q k ^ 2) ∧ (∫ k, q k ^ 2) ≤ S₂^2 ∧
      ‖f₂‖^2 ≤ (∫ k : ℂ, (k.re / √((k.re^2+k.im^2)^2+l^2*k.re^2))^2 * q k ^ 2) ∧
      (∫ t, (r X t)^2 + (r Y t)^2) ≤ U^2 ∧
      R^2 ≤ (∫ t, (W₁ t*r X t-W₂ t*r Y t)^2 + (W₂ t*r X t+W₁ t*r Y t)^2) ∧
      V ≤ S₂/√2 + l*R ∧
      ∀ x : E, ‖x‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ y : E, ‖x-y‖ < ε ∧
        ∃ (b z u : ℝ) (p : ℂ → ℝ), Integrable (fun k => p k ^ 2) ∧ (∫ k, p k ^ 2) ≤ 1 ∧
          z^2 ≤ (∫ k : ℂ, (k.im^2 / √((k.re^2+k.im^2)^2+l^2*k.re^2))^2 * p k ^ 2) ∧
          b^2 ≤ (∫ k : ℂ, (k.re / √((k.re^2+k.im^2)^2+l^2*k.re^2))^2 * p k ^ 2) ∧
          (binder_type% slices in (inc_smooth_six b z u)) ∧
          |inner ℝ y f₁| ≤ u*S₁ ∧ ∀ a, |inner ℝ y (RZ a)| ≤ u*L*‖a‖) :
    ‖f₁‖ ≤ 0.26*S₁ ∧ ‖f₂‖ ≤ S₂/l ∧
    ‖B‖ ≤ 2*0.052 + 0.26*l*0.040 ∧ ‖C‖ ≤ 2*0.00016 + l*(H+D) ∧
    ‖C.comp F‖ ≤ 2*0.00016*(0.052+0.00016) + l*(0.052*(J+D)+0.00016*(H+D)) ∧
    ‖F‖ ≤ 0.052+0.00016 ∧ ‖G‖ ≤ 0.052+0.00016 ∧
    V ≤ S₂/√2 + l*√(0.052^2+0.00016^2)*U := by
  obtain ⟨T,RW,RZ,W,Z,N,M,P,r,q,R,hi,hr,hw,hz,hT,hN,hP,hM,hmn,hpn,hH,hJ,
    hB,hC,hF,hG,hq,hq',hf,hU,hR,hV,tests⟩ := ops
  have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have hW := inc_velocity_sup volume r W W₁ 0.052 (by norm_num) (fun x => (hp x).1) hi hr hw
  have hZ := inc_velocity_sup volume r Z W₂ 0.00016 (by norm_num) (fun x => (hp x).2) hi hr hz
  obtain ⟨hf₁,hRZ⟩ := inc_dense_test l S₁ L hl hs hL f₁ RZ (by
    intro x hx ε hε
    obtain ⟨y,hy,b,z,u,p,hi,hp,hz,hb,s,hf,ha⟩ := tests x hx ε hε
    obtain ⟨d,hd,hu⟩ := inc_smooth_six b z u s
    exact ⟨y,hy,b,d,z,u,inc_symbol_energy l b z hl₀ p hi hp hz hb,hd,hu,hf,ha⟩)
  obtain ⟨hb,hc,hf',hg⟩ := inc_first_blocks T RW RZ W Z N M P B C F G l 0.040 (H+D)
    hl₀.le hW hZ hT hN hP hM hH (hRZ.trans (mul_le_mul_of_nonneg_left hL' (by norm_num))) hB hC hF hG
  have he := inc_comp_bound T RW W Z N M P F C l (H+D) (J+D) hl₀.le hW hZ hT hN hP
    hmn hpn hH hJ hf' hF hC
  have hprod := inc_rot_product volume W₁ W₂ (r X) (r Y) U R (ae_of_all _ hp)
    ((hi X).add (hi Y)) hU hu hR
  refine ⟨hf₁,inc_second_row l S₂ hl₀ ht f₂ q hq hq' hf,hb,hc,he,hf',hg,hV.trans ?_⟩
  rw [mul_assoc l]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hprod hl₀.le) _

#print axioms inc_dual_rows
end Karman.Wake
