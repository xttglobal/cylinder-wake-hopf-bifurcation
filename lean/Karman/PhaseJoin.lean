import Karman.ModeProj
import Karman.ModeRead
import Karman.ModeTest
import Karman.ModeMass
import Karman.JetRoot
import Karman.PhaseCovariant
import Karman.HalfProj
import Karman.SepProbe
import Karman.EigenCurve
import Karman.PeriodOp
import Karman.PeriodicAgree
import Karman.ShiftMode
import Karman.RevTest
import Karman.MeanPressure
import Karman.ZeroWave
import Karman.PhaseSub
import Karman.PhaseTrig
import Karman.ReversePhase
import Karman.AnchorPeriod
import Karman.PhaseTrans
import Karman.PhaseDimension
import Karman.PhaseSurj
import Karman.PhaseSplit
import Karman.PhaseQuarter
import Karman.PhaseHalf
import Karman.PhaseIndex
import Karman.PhaseFredholm
import Karman.PhaseZero
import Karman.PhaseSize
import Karman.PhaseBack
import Karman.HalfKernel
import Karman.CubicAny
import Karman.NormalFamily
import Karman.FourierKer
import Karman.RotCoord
import Karman.RotMode
import Karman.HarmonicMass

/-! Construction of the phase slice from the two Fourier coordinates. -/
namespace Karman.Wake
open Set Filter MeasureTheory
open scoped Topology

/-- The projected eigenbranch gives transversality. The two rotating coordinates
identify a closed complement and give a representative of every nearby orbit. -/
theorem phase_join {b : ℝ → Flow} {μ : ℝ → ℂ} {l w q p : ℝ} {A B C H D : ℂ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : StreamPencil E} {v₀ z₀ : E}
    {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Xw : Type} [NormedAddCommGroup Xw] [NormedSpace ℝ Xw] [CompleteSpace Xw]
    {Dom Cod : Type} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup Cod] [NormedSpace ℝ Cod] {T₀ : Dom →L[ℝ] Cod}
    (data :
      ∃ (T : ℝ → X →L[ℝ] F) (B₀ : X →L[ℝ] F)
        (N : X →L[ℝ] X →L[ℝ] F) (v : X) (Y₁ : F →L[ℝ] E) (V₁ : X → E)
        (R : ℝ → X →L[ℝ] X) (U : ℝ → F →L[ℝ] F) (v₁ : ℝ → X) (J₀ : F →L[ℝ] F)
        (d h : X) (fa fh : F)
        (rep : X → Oscillation) (M : X →L[ℝ] EnergySpace)
        (a c : Point → EuclideanSpace ℝ (Fin 2))
        (Pk : ℕ → F →ₗ[ℝ] Field ℂ) (Pm : F →ₗ[ℝ] Field ℝ)
        (P : ℝ → Field ℝ → F →ₗ[ℝ] ℝ)
        (G : ℕ → X → Jet ℂ) (r : ℝ),
        (binder_type% data in (period_op q b l T)) ∧
        (∀ x, Y₁ (T l x) = ((l:ℂ) / LC) • L.op (selected L.scalar) (V₁ x)) ∧
        (binder_type% data in (phase_fredholm (U := Xw) l w q (b l).vel (T l) T₀ rep M)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ x, Z (G k x) ∧ H₂ (G k x).u) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ x, ∃ p : Pressure ℂ, D1 2 p ∧ ∀ᵐ y ∂dx, ∀ i,
          Pk k (T l x) y i = (k:ℂ) * (w:ℂ) * Complex.I * (G k x).u y i -
            lin l (b l).vel (G k x) y i + p.grad y i) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ x, (G k x).u =ᵐ[dx] timeMode k (rep x)) ∧
        (∀ x, ∃ p : Pressure ℝ, D1 q p ∧ ∀ᵐ y ∂dx, ∀ i,
          Pm (T l x) y i = -lin l (b l).vel (rep x).mean y i + p.grad y i) ∧

        DifferentiableAt ℝ v₁ l ∧ v₁ l = v ∧ (∀ x, Y₁ (J₀ x) = Complex.I • Y₁ x) ∧
        (∀ᶠ s in 𝓝 l, T s (v₁ s) = ((w : ℂ) * Complex.I - μ s).im • B₀ (v₁ s) -
          ((w : ℂ) * Complex.I - μ s).re • J₀ (B₀ (v₁ s))) ∧
        Y₁ (B₀ v) = (Complex.I / (T0:ℂ)) • L.M v₀ ∧
        (∀ t x, ∀ᵐ y ∂spacetime, oscillatory (rep (R t x)) y = ((rep x).W (y.1+t)).u y.2) ∧
        (∀ t x, (rep (R t x)).mean.u =ᵐ[dx] (rep x).mean.u) ∧
        Function.Periodic P (2*Real.pi) ∧
        (∀ θ y, ∀ᵐ t ∂dτ, ∀ φ, Test φ → P t φ (U θ y) = P (t+θ) φ y) ∧
        (binder_type% data in (half_proj (modeProj Y₁ z₀ D) U)) ∧
        -(l • N v v) = fa + fh ∧ T l d = fa ∧ T l h = fh ∧
        inner ℂ z₀ (Y₁ (N d v + N v d)) = A+B+C ∧ inner ℂ z₀ (Y₁ (N h v + N v h)) = H ∧
        MemLp a 2 dx ∧ MemLp c 2 dx ∧
        (⇑(M v) =ᵐ[spacetime] fun y => Real.cos y.1 • a y.2 - Real.sin y.1 • c y.2) ∧
        (∫ x, ‖a x‖^2 + ‖c x‖^2 ∂dx) = p^2 ∧
        (∀ y, Y (rep y) ∧ waveform (rep y) = M y) ∧
        (∀ x, ‖x‖ = Xnorm q (rep x).mean + Ynorm (rep x)) ∧
        (∀ x, X₀ q (rep x).mean) ∧
        0 < r ∧
        (binder_type% data in (sep_probe P)) ∧
        (∀ p x, binder_type% data in (periodic_agree q (rep x)
          (b (if |p-l| < r then p else l)).vel p w (fun t φ => P t φ (T p x)) (fun t φ => P t φ (B₀ x))
          (fun t φ => P t φ (N x x)))) ∧
        (∀ a : Oscillation, X₀ q a.mean → Y a →
          ∃ y, M y = waveform a ∧ (rep y).mean.u =ᵐ[dx] a.mean.u))
    (periodFredholm : binder_type% periodFredholm in galdi_oscillatory)
    (hq : admissible q) (hu : Karman.Wake.X q (b l).vel) (hL : Function.Surjective T₀)
    (hD : D = modeD L v₀ z₀)
    (hdual : ∀ x, inner ℂ z₀ (L.op (selected L.scalar) x) = 0)
    (hAnalytic : AnalyticFlow q b l)
    (cross : Crossing b μ l w)
    (h₁ : H1 q l (b l).vel)
    (hl : l ∈ Ioo 23.4639607 23.4639762) (hw : w ∈ Ioo 8.5560509 8.5560587)
    (hr : (deriv μ l).re ∈ Ioo 0.09567 0.09870) (hi : (deriv μ l).im ∈ Ioo 0.39844 0.40147)
    (hx : ((l:ℂ) * (A+B+C+H) / D).re ∈ Ioo 0.00156494 0.0043421)
    (hy : -((l:ℂ) * (A+B+C+H) / D).im ∈ Ioo 0.0074500 0.0151670)
    (hp : p ∈ Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186)) :
    Family q b l w := by
  obtain ⟨T,B₀,N,v,Y₁,V₁,R,U,v₁,J₀,d,h,fa,fh,rep,M,a,c,Pk,Pm,Pi₀,G,r,ht₁,hfirstOp,blocks,
    hZ,hres,hcoeff,hpr,hv₁,hv₁l,hj₁,heq,hb₁,hshift,hshm,hperP,hU,hg,hf,hd,hh,hm₁,hm₂,haa,hc',
    hm',hpn,hrep,hnorm,hX,hr₀,hs₀,htests,hback⟩ := data
  have hzero := phase_zero q rep M hnorm hX hrep
  have hk : (0 : ℝ) < 1 := zero_lt_one
  have hsize (x : X) : Xnorm q (rep x).mean + Ynorm (rep x) ≤ 1 * ‖x‖ :=
    by rw [one_mul, ← hnorm]
  let proj₁ := modeProj Y₁ z₀ D
  have hP₁ := mode_proj Y₁ z₀ D
  have hnD : D ≠ 0 := by
    intro hz
    norm_num [hz, Set.mem_Ioo] at hx
  have hproj₁ := mode_test proj₁ Y₁ z₀ D hP₁ (L.op (selected L.scalar)) ((l:ℂ)/LC) (T l)
    V₁ hdual hfirstOp
  obtain ⟨hj,hb⟩ := mode_read proj₁ Y₁ z₀ D hP₁ hnD J₀ (B₀ v) v₀ L.M hD hj₁ hb₁
  have hm : proj₁ (N d v + N v d) = (A+B+C)/D := by rw [show proj₁ = modeProj Y₁ z₀ D from rfl, hP₁, hm₁]
  have hh' : proj₁ (N h v + N v h) = H/D := by rw [show proj₁ = modeProj Y₁ z₀ D from rfl, hP₁, hm₂]
  have ht := period_op q b l T ht₁ hAnalytic
  obtain ⟨hv,α,hα,hαl,he⟩ := eigen_curve l w μ T B₀ proj₁ v₁ J₀ cross.2.2.1 hv₁
    (by rw [hv₁l]; exact hb) hj heq
  rw [hv₁l] at hv
  have hsep := sep_probe Pi₀ hs₀
  have hφ := half_proj proj₁ U hg
  obtain ⟨hT,hB,hN⟩ := phase_covariant Pi₀ R U w T B₀ N q rep
    (fun p => (b (if |p-l| < r then p else l)).vel) hsep hperP hU hshift hshm hX
    (fun x => (hrep x).1) htests
  have hproj (p : ℝ) (hpl : |p-l| < r) (x) (a : Oscillation)
      (ha : X₀ q a.mean) (hy : Y a) (he : M x = waveform a) (hm : (rep x).mean.u =ᵐ[dx] a.mean.u) :=
    periodic_agree q (rep x) (b p).vel p w (fun t φ => Pi₀ t φ (T p x))
      (fun t φ => Pi₀ t φ (B₀ x)) (fun t φ => Pi₀ t φ (N x x)) (by
        simpa only [if_pos hpl] using htests p x)
      (hX x) (hrep x).1 a ha hy ((hrep x).2.trans he) hm
  obtain ⟨hfin,hind⟩ := phase_fredholm (U := Xw) l w q (b l).vel (T l) T₀ rep M blocks
    periodFredholm hq (lt_trans (by norm_num) hl.1) (lt_trans (by norm_num) hw.1) hu h₁ hL
    Pm hpr hzero hnorm hX hrep hback
  have hG (k : ℕ) (hk : 1 ≤ k) :=
    shift_mode (T l) k l w (b l).vel (G k) (Pk k) (hZ k hk) (hres k hk)
  have hmean := mean_pressure (T l) q l (b l).vel (fun x => (rep x).mean) Pm hpr
  have huni (x) (hx : T l x = 0) (h : ∀ k : ℕ, 1 ≤ k → (G k x).u =ᵐ[dx] 0) : x = 0 := by
    obtain ⟨p,hp',he'⟩ := hmean x hx
    apply hzero x _ (h₁ _ (hX x) p hp' he')
    rw [← (hrep x).2]
    exact zero_wave _ (hrep x).1 fun k hk => (hcoeff k hk x).symm.trans (h k hk)
  have hfirst (x) : (G 1 x).u =ᵐ[dx] firstMode (rep x) := by
    have eq : timeMode 1 (rep x) = firstMode (rep x) := by
      funext z i
      simp only [timeMode, firstMode, Nat.cast_one, neg_mul, one_mul]
    exact eq ▸ hcoeff 1 le_rfl x
  have hlin := phase_sub rep M R hrep hshift (G 1) hfirst v
  obtain ⟨hiso,hcomp⟩ := phase_action rep M (fun θ => R θ) hrep hshift
  have hrot := phase_trig rep M R hrep hshift v a c hm'
  have lift := anchor_period (l := l) b T B₀ N rep M (lt_trans (by norm_num) hw.1) hrep hX (by
    filter_upwards [Metric.ball_mem_nhds l hr₀] with p hpl
    rw [Metric.mem_ball, Real.dist_eq] at hpl
    intro x
    filter_upwards [hproj p hpl x (rep x) (hX x) (hrep x).1 (hrep x).2.symm
      Filter.EventuallyEq.rfl] with t ht'
    exact fun φ hφ => ⟨Pi₀ t φ,ht' φ hφ⟩)
  have hn : M v ≠ 0 := by
    have h := first_harmonic_norm (M v) a c haa hc' hm'
    rw [hpn] at h
    have hp' : 0 < p := lt_trans (by norm_num) hp.1
    intro hz
    rw [hz, norm_zero, zero_pow (by decide)] at h
    exact (mul_pos Real.pi_pos (sq_pos_of_pos hp')).ne h
  obtain ⟨φ,ψ,hp₁,hq₁,hP,hQ⟩ := rot_coord M R v hn hiso hcomp (rot_mode M R v a c hm' hrot)
  have h2 : H2 l w (b l).vel := cross.2.2.2.2.2.1
  have hn₁ : ¬ (G 1 v).u =ᵐ[dx] 0 := by
    intro hzero
    apply hn
    rw [huni v hv (by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hk'
      · exact hzero
      obtain ⟨C, _, hbound⟩ := (h2.2.2 k hk').2.1
      have hmode := hG k hk _ hv
      have h := hbound _ 0 hmode
      rw [lpNorm_zero, mul_zero] at h
      exact (lpNorm_eq_zero hmode.2.1.1 two_ne_zero).mp (le_antisymm h lpNorm_nonneg)), map_zero]
  let P := φ.comp M
  let Q := ψ.comp M
  let Z := (P.prod Q).ker
  let ι := Z.subtypeL
  have hι : Function.Injective ι := Subtype.val_injective
  have hc : ∀ z, P (ι z) = 0 ∧ Q (ι z) = 0 := by
    intro z
    have h : (P (ι z), Q (ι z)) = ((0:ℝ), (0:ℝ)) := z.property
    exact Prod.mk.inj h
  have hz : ∀ x, P x = 0 → Q x = 0 → ∃ z, ι z = x := by
    intro x hx hy
    exact ⟨⟨x, show (P x, Q x) = ((0:ℝ), (0:ℝ)) by rw [hx, hy]⟩, rfl⟩
  have ht₀ := fun θ => hT θ l
  let v₂ := -(R (Real.pi / 2) v)
  obtain ⟨hp₂,hq₂,hv₂⟩ := phase_quarter (T l) P Q R U v hp₁ hq₁ hv hP hQ ht₀
  have hspan := fourier_ker h2 (T l) v v₂ G hv hv₂ hG huni hn₁ hlin
  have hs := phase_odd (T l) P Q R U v hp₁ hq₁ hv hP hQ ht₀ hspan
  obtain ⟨hinj,hsplit⟩ := phase_split (T l) P Q ι v v₂ hp₁ hq₁ hp₂ hq₂ hv hv₂ hspan hι hc hz
  have hd₂ := phase_dimension (T l) P Q v v₂ hp₁ hq₁ hp₂ hq₂ hv hv₂ hspan
  have ha := phase_trans T proj₁ v₁ μ l w ht.differentiableAt hv₁
    (cross.1 l cross.2.1).2.2.2.1 cross.2.2.1 hproj₁ α hα hαl he
  rw [hv₁l] at ha
  have hm₀ : (deriv μ l).re ≠ 0 := ne_of_gt (lt_trans (by norm_num) hr.1)
  have honto := phase_surj proj₁ (deriv μ l) hm₀ (deriv T l v) (B₀ v) ha hb
  have hsur := phase_index (T l) proj₁ ι honto hproj₁ (hind.trans hd₂) hsplit
  haveI : CompleteSpace Z := (P.prod Q).isClosed_ker.completeSpace_coe
  obtain ⟨R₀,hR₀⟩ := phase_half P Q ι hι hc hz R hP hQ
  have hsum := half_range ι P Q hz (fun θ x => R θ x) hP hQ
  have hker := half_kernel (T l) N proj₁ v ι hinj (R Real.pi) (U Real.pi) hs hsum
    (hT Real.pi l) (hN Real.pi) hφ
  have hmix := cubic_any (T l) N proj₁ l v d h fa fh A B C H D hf hd hh hm hh' hker
  have rev := phase_back T B₀ N v l w ι q b rep φ ψ r 1 hr₀ hk M R U hp₁ hq₁ hz hP hQ hT hB hN (by
    intro t f u ht _ hper
    obtain ⟨y,hy,hmean'⟩ := hback u hper.2.1 hper.2.2.1
    have hR := phase_size q rep M R hrep hX hnorm hshift hshm u hper.2.1 hper.2.2.1 y hy hmean'
    have heq := rev_test (w₀ := w) (T t) B₀ N y Pi₀ hsep (by
      filter_upwards [hproj t ht y u hper.2.1 hper.2.2.1 hy hmean'] with s hs'
      exact fun φ hφ => hs' φ hφ f) hper
    exact ⟨y,hy,heq, fun θ => ⟨(hR θ).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg (f - w))) hk.le),
      reverse_phase rep M R hrep hshift hshm u hper.2.2.1
        hper.2.2.2.1 y hy hmean' θ⟩⟩)
  exact normal_family hl hw hr hi hx hy hp T B₀ N v proj₁ ι ht hv hproj₁ hinj hsur ha hb R₀
    (R Real.pi) (U Real.pi) hs hR₀ (hT Real.pi) (hB Real.pi) (hN Real.pi) hφ hmix
    rep M a c haa hc' hm' hpn hrep 1 hsize lift φ ψ r 1 hr₀ hk rev

#print axioms phase_join
end Karman.Wake
