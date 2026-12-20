import Karman.NormalBranch
import Karman.NormalUnique
import Karman.NormalForward
import Karman.NormalWave
import Karman.HalfEquiv
import Karman.InverseBound
import Karman.ProjectionJoin
import Karman.ProjectedFamily
import Karman.HarmonicMass

/-! The analytic implicit function argument for the periodic family in Theorem A. -/

namespace Karman.Wake
open Set Filter MeasureTheory
open scoped Topology

/-- The physical equation in phase coordinates determines an analytic branch,
and the two projected coefficients give its direction, frequency and energy slopes. -/
theorem normal_family {b : ℝ → Flow} {l w q p : ℝ} {g m : ℂ}
    (hl : l ∈ Ioo 23.4639607 23.4639762) (hw : w ∈ Ioo 8.5560509 8.5560587)
    (hr : m.re ∈ Ioo 0.09567 0.09870) (hi : m.im ∈ Ioo 0.39844 0.40147)
    (hx : g.re ∈ Ioo 0.00156494 0.0043421) (hy : -g.im ∈ Ioo 0.0074500 0.0151670)
    (hp : p ∈ Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186))
    {X F Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (T : ℝ → X →L[ℝ] F) (B : X →L[ℝ] F) (N : X →L[ℝ] X →L[ℝ] F)
    (v : X) (π : F →L[ℝ] ℂ) (ι : Z →L[ℝ] X)
    (ht : AnalyticAt ℝ T l) (hv : T l v = 0) (hπ : ∀ x, π (T l x) = 0)
    (hinj : Function.Injective ((T l).comp ι))
    (hsur : ∀ y, π y = 0 → ∃ z, T l (ι z) = y)
    (ha : π (deriv T l v) = -m) (hb : π (B v) = Complex.I)
    (R : Z →L[ℝ] Z) (S : X →L[ℝ] X) (U : F →L[ℝ] F)
    (hs : S v = -v) (hι : ∀ z, S (ι z) = -(ι (R z)))
    (htt : ∀ t y, U (T t y) = T t (S y)) (hbb : ∀ y, U (B y) = B (S y))
    (hn : ∀ y, U (N y y) = N (S y) (S y)) (hφ : ∀ y, π (U y) = -π y)
    (hg : ∀ r : X, T l r = -(l • N v v) → g = l • π (N r v + N v r))
    (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace)
    (a c : Point → EuclideanSpace ℝ (Fin 2))
    (haa : MemLp a 2 dx) (hc : MemLp c 2 dx)
    (hm : ⇑(M v) =ᵐ[spacetime] fun y => Real.cos y.1 • a y.2 - Real.sin y.1 • c y.2)
    (hpn : (∫ x, ‖a x‖^2 + ‖c x‖^2 ∂dx) = p^2)
    (hrep : ∀ y, Y (rep y) ∧ waveform (rep y) = M y)
    (C : ℝ) (hsize : ∀ y, Xnorm q (rep y).mean + Ynorm (rep y) ≤ C * ‖y‖)
    (lift : ∀ᶠ y in 𝓝 (l, w, (0 : X)), M y.2.2 ≠ 0 →
      T y.1 y.2.2 + (y.2.1 - w) • B y.2.2 + y.1 • N y.2.2 y.2.2 = 0 →
      Periodic q y.1 y.2.1 (b y.1).vel (rep y.2.2))
    (φ ψ : EnergySpace →L[ℝ] ℝ) (r K : ℝ) (hr₀ : 0 < r) (hk : 0 < K)
    (rev : ∀ t f u, |t-l| < r → size q w f u < r → Periodic q t f (b t).vel u →
      ∃ (x θ : ℝ) (z : Z), 0 ≤ x ∧ φ (waveform u) = x * Real.cos θ ∧
      ψ (waveform u) = x * Real.sin θ ∧
      let y := x • v + ι z
      ‖y‖ ≤ K * size q w f u ∧ y ≠ 0 ∧ Translate u (rep y) ∧
      T t y + (f - w) • B y + t • N y y = 0) :
    Family q b l w := by
  have hnr : m.re ≠ 0 := ((show (0:ℝ) < 0.09567 by norm_num).trans hr.1).ne'
  have he := half_equiv T B N v w ι R S U hs hι htt hbb hn
  have hz := half_zero N v S U π hs hn hφ
  obtain ⟨L,W,Q,hL,hW,hQ,al,aw,aq,ev,eq,hu⟩ :=
    normal_branch T B v l w π m hnr ht hπ Z ι hinj hsur ha hb N hv R he
  have proj := projection_join N π T B L W Q l w m hL hW al aw ev aq.differentiableAt
    ht.differentiableAt hπ (hQ.symm ▸ ha) (hQ.symm ▸ hb) (by rw [hQ]; exact hz) eq g
    (by rw [hQ]; exact hg)
  obtain ⟨hY,h0,hd,hsz⟩ := normal_wave rep M Q q w W aq.continuousAt aw.continuousAt hW hrep C hsize
  have hnz : M (Q 0) ≠ 0 := by
    rw [hQ]
    have hpow := first_harmonic_norm (M v) a c haa hc hm
    rw [hpn] at hpow
    have hpos : 0 < p := lt_trans (by norm_num) hp.1
    intro h
    rw [h, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at hpow
    exact (mul_pos Real.pi_pos (pow_pos hpos 2)).ne hpow
  have hper := normal_forward T B N rep b q l w L W Q al.continuousAt aw.continuousAt
    aq.continuousAt hL hW eq M hnz lift
  obtain ⟨D,hD,hinv⟩ := normal_bound T l π hπ Z ι hinj hsur
  have huniq := normal_unique T B N v l w ι q b rep φ ψ r K hr₀ hk rev ht.continuousAt hv
    D hD hinv L W Q hu
  rw [hQ] at hd
  exact family_from_projection hl hw hr hi hx hy hp L W (fun x => rep (x • Q x)) hL hW al aw ev
    proj (M v) a c haa hc hm hpn hY h0 hd (by rw [hW]; exact hsz) hper
    (by rw [hL,hW]; exact huniq)

#print axioms normal_family
end Karman.Wake
