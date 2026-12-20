import Karman.StreamBand
import Karman.JetRoot
import Karman.GaldiSpectrum
import Karman.LowJoint
import Karman.HighJoint
import Karman.ShiftBand
import Karman.AllHarmonics
namespace Karman.Wake
open Set Filter Metric MeasureTheory
open scoped Topology Real InnerProduct
open JetData

/-- Transfer the low and static two-parity comparisons to the harmonic resolvent. -/
theorem cylinder_harmonics (b : ℝ → Flow) (steady : SteadyBranch b)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (realP : ℝ → StreamPencil E)
    (root : ∀ l ∈ J, ‖selected (movingScalar realP l)‖ < 0.068)
    (rotδ rotγ : ℕ → ℝ) (top : ℕ → Bool → ℝ)
    (hLowGram : ∀ k : ℕ, 2 ≤ k → k < 12 →
      1 + (rotδ k)^2 < (1.0018:ℝ)^2 ∧
      (5404319552844595/18014398509481984:ℝ) - rotγ k - 1.0018*(LC*0.0000002*64.75) > 0.29969 ∧
      ∀ j : Bool, let σ : ℝ := lowSigma k
        top k j < (0.29969 - 1.0018 * σ) /
          (1 + ((σ + 0.00138) / (3602879701896397 / 18014398509481984))^2 +
            (0.0215 / (5404319552844595 / 36028797018963968))^2))
    (κ₁₂ : ℝ)
    (h12 : 8*κ₁₂*31^4 > (66.5:ℝ)^4 ∧ rotδ 12*8.55 > 1.014*0.091*κ₁₂/12 ∧
      ∀ j : Bool, (8106479329266893/18014398509481984:ℝ) - rotγ 12 -
        1.014*(LC*0.0000002*31) - top 12 j > 1.014*0.091)
    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
    {HS : ℕ → Type}
    [∀ k, NormedAddCommGroup (HS k)] [∀ k, InnerProductSpace ℂ (HS k)] [∀ k, CompleteSpace (HS k)]
    (galdi : ∀ D : Set Point, ExteriorDomain D → ∀ q, admissible q →
      ∀ l : ℝ, 0 < l → ∀ u : Jet ℝ, Exterior.X D q u →
      (Exterior.imaginarySpectrum D l u).Countable ∧
      (∀ z ∈ Exterior.imaginarySpectrum D l u,
        (∃ v, Exterior.Shifted D l u z v 0 ∧ ¬ v.u =ᵐ[Exterior.dx D] 0) ∧
        (∀ᶠ y in 𝓝[≠] z, y ∉ Exterior.spectrum D l u) ∧
        FiniteDimensional ℂ (Exterior.algebraicSpace D l u z)) ∧
      (∀ z : ℂ, AccPt z (Filter.principal (Exterior.imaginarySpectrum D l u)) → z = 0))

    (U : ∀ k, ℝ → HS k →L[ℂ] HS k)
    (low : ∀ l ∈ Ioo 23.4639607 23.4639762, (tracked (movingScalar realP) l).re = 0 →
      |LC / l * (tracked (movingScalar realP) l).im - 8.5561| < 0.00251 →
      ∀ k : ℕ, 2 ≤ k → k < 12 →
      let z := tracked (movingScalar realP) l
      let L := U k l
      ∃ (n : ℕ) (B : HS k →L[ℂ] HS k) (Λ : HS k →L[ℂ] EuclideanSpace ℂ (Fin n))
        (P : HS k →L[ℂ] Stress) (g m : HS k → ℝ) (d : ℂ) (r ω : ℝ),
        0.1868 * k ≤ r ∧ |(k : ℝ) * 8.5561 - ω| ≤ 0.000001 * k ∧
        (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / r) ∧
        (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotδ k : ℂ) * Complex.I ∧
        (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.0000002*64.75 * ‖w‖^2 ∧
          ((5404319552844595/18014398509481984:ℝ)-rotγ k)*‖w‖^2 ≤
            (d * (inner ℂ w (L w) + z)).re + ‖Λ w‖^2) ∧
        (∀ x y, ‖inner ℂ y ((L - B) x)‖ ≤
          |l - LC| / l * g x * g y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
          (0.32 * |l - LC| + LC * 0.000002) * m x * g y +
            |(k : ℝ) * (LC / l * z.im) - ω| * m x * m y) ∧
        (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
           (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HS k)
           (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
          (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
          (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
            ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
            ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
          (∀ x, 0 ≤ (inner ℂ x (((max (top k true) (top k false)-e : ℝ) •
              ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)) ∧
        (∀ v, Shifted l (b l).vel (k * z) v 0 → ∃ x, L x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)))
    (rotated : ∀ l ∈ Ioo 23.4639607 23.4639762, (tracked (movingScalar realP) l).re = 0 →
      |LC / l * (tracked (movingScalar realP) l).im - 8.5561| < 0.00251 →
      ∃ (V : Jet ℂ → HS 12) (n : ℕ) (Λ : HS 12 →L[ℂ] EuclideanSpace ℂ (Fin n))
          (P : HS 12 →L[ℂ] Stress), (∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0) ∧
        (∀ v, Z v → V v = 0 → v.u =ᵐ[dx] 0) ∧ (∀ v, ‖P v‖ ≤ ‖v‖) ∧
        (∀ v, Z v → ∃ r : ℝ, r ≤ 1.014*(LC*0.0000002*31)*‖V v‖^2 ∧
          ((8106479329266893/18014398509481984:ℝ) - rotγ 12)*‖V v‖^2 ≤
            highForm l (b l).vel (tracked (movingScalar realP) l) (rotδ 12) 12 v + ‖Λ (V v)‖^2 + r) ∧
        (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
           (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
          (∀ x y w, inner ℂ x (Λ w) = inner ℂ (T x y) (P w)) ∧
          (∀ x y, ‖T x y‖^2 ≤
            ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
          (∀ x, 0 ≤ (inner ℂ x (((max (top 12 true) (top 12 false)-e : ℝ) •
              ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) :
    let j := movingScalar realP
    (∀ t ∈ Ioo 23.4639607 23.4639762, (tracked j t).re = 0 →
      ∀ k : ℕ, 2 ≤ k → k < 12 → (∀ x, 0.0733 * ‖x‖ ≤ ‖U k t x‖) ∧ Function.Bijective (U k t)) ∧
    (∀ t ∈ Ioo 23.4639607 23.4639762, (tracked j t).re = 0 →
      ∀ k : ℕ, 2 ≤ k → Resolvent t (b t).vel (k * tracked j t)) := by
  let j := movingScalar realP
  have lower (t : ℝ) (ht : t ∈ Ioo 23.4639607 23.4639762) (hz : (tracked j t).re = 0)
      (k : ℕ) (hk : 2 ≤ k) (hk' : k < 12) : (∀ x, 0.0733 * ‖x‖ ≤ ‖U k t x‖) ∧ Function.Bijective (U k t) := by
    have hj : t ∈ J := ⟨le_trans (by norm_num) ht.1.le, le_trans ht.2.le (by norm_num)⟩
    obtain ⟨n,B,Λ,P,g,m,d,r,ω,hr,hω,hP',hg,hm,hg₀,hm₀,hd,hc,hΔ,hG,_⟩ :=
      low t ht hz (tracked_band hj (root t hj)).2 k hk hk'
    have hs := shift_band (tracked_band hj (root t hj)).2.le hω
    obtain ⟨n',X,Y,S,e,v,T,hid,hj',hs'⟩ := hG
    obtain ⟨hd',hc',hb⟩ := hLowGram k hk hk'
    exact low_joint (U k t) B Λ P g m d hj hk hr hs hP' hg hm hg₀ hm₀ _ _ hd hd' hc' hc hΔ
      _ (lowSigma k) (lowSigma_ge k)
      (max_lt (hb true) (hb false)) X Y S e v T hid hj' hs'
  have harmonics : ∀ t ∈ Ioo 23.4639607 23.4639762, (tracked j t).re = 0 →
      ∀ k : ℕ, 2 ≤ k → Resolvent t (b t).vel (k * tracked j t) := by
    intro t ht hz
    have hj : t ∈ J := ⟨le_trans (by norm_num) ht.1.le, le_trans ht.2.le (by norm_num)⟩
    obtain ⟨V,n,Λ,P,hn,hV,hP,hc,n',X,Y,S,e,T,hid,hj',hs'⟩ := rotated t ht hz (tracked_band hj (root t hj)).2
    have hi := (tracked_band hj (root t hj)).1
    have hd : 0 ≤ rotδ 12 := by
      have hk : 0 < κ₁₂ := by linarith only [h12.1]
      linarith only [h12.2.1, hk]
    have hg : (8106479329266893/18014398509481984:ℝ) - rotγ 12 -
        1.014*(LC*0.0000002*31) - max (top 12 true) (top 12 false) > 1.014*0.091 := by
      rcases le_total (top 12 true) (top 12 false) with h|h
      · rw [max_eq_right h]
        exact h12.2.2 false
      · rw [max_eq_left h]
        exact h12.2.2 true
    refine high_joint (lt_trans (by norm_num) ht.1) hz hi
      (galdi_harmonic galdi steady hj hz hi) ?_ _ _ _ V Λ P hd hV hP hn hg hc X Y S e T hid hj' hs'
    intro k hk hk' v hv
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hgraph⟩ :=
      low t ht hz (tracked_band hj (root t hj)).2 k hk hk'
    obtain ⟨x,hx,hx'⟩ := hgraph v hv
    apply hx'
    have h := (lower t ht hz k hk hk').1 x
    rw [hx, norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (by norm_num))
  exact ⟨lower,harmonics⟩

#print axioms cylinder_harmonics
end Karman.Wake

